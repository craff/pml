/* Runtime of the programs compiled by PML. It is compiled to LLVM and linked with the
   program, whose values are in the native stack. */
#include <setjmp.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <time.h>
#include <pthread.h>
#include <sched.h>

/* {5 What depends on the system} */

#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#include <malloc.h>
#include <windows.h>
#define aligned_alloc(a, n) _aligned_malloc(n, a)
#else
#include <errno.h>
#include <signal.h>
#include <sys/mman.h>
#ifndef __FreeBSD__
#include <alloca.h>
#endif
#endif

/* The functions that the program calls, or that call it, have the same conventions for all
   the systems. */
#ifdef _WIN32
#define API __attribute__((sysv_abi))
#else
#define API
#endif

_Noreturn API void pml_abort(const char *msg);
typedef uintptr_t word;

/* The names in the object file. macOS adds an underscore to the ones of C. */
#ifdef __APPLE__
#define NAME(s) "_" s
#else
#define NAME(s) s
#endif

#if defined(_WIN32)
void *_AddressOfReturnAddress(void);
#define CALLER_SP() ((char *)_AddressOfReturnAddress() + 8)
#elif defined(__x86_64__)
#define CALLER_SP() ((char *)__builtin_frame_address(0) + 16)
#else
#define CALLER_SP() ((char *)__builtin_sponentry())
#endif

static int nb_processors(void) {
#ifdef _WIN32
  return GetActiveProcessorCount(ALL_PROCESSOR_GROUPS);
#else
  return sysconf(_SC_NPROCESSORS_ONLN);
#endif
}

/* The functions that use them save all the registers in their frame. */
#ifdef __x86_64__
typedef void *registers[5];
#ifdef _WIN32
/* The frame pointer that LLVM keeps there is not the right one. */
#define SETJMP(regs)                                                                \
  (__builtin_setjmp(regs) || ({ __asm__("mov %%rbp, %0" : "=m"((regs)[0])); 0; }))
#else
#define SETJMP(regs) __builtin_setjmp(regs)
#endif
#define LONGJMP(regs) __builtin_longjmp(regs, 1)
#else
typedef jmp_buf registers;
#define SETJMP(regs) setjmp(regs)
#define LONGJMP(regs) longjmp(regs, 1)
#endif

/* Reserved memory is only used after [commit]. */
#ifdef _WIN32
static void commit(void *p, size_t n) {
  if (!VirtualAlloc(p, n, MEM_COMMIT, PAGE_READWRITE)) pml_abort("out of memory");
}
static void *reserve(size_t n) {
  void *p = VirtualAlloc(0, n, MEM_RESERVE, PAGE_READWRITE);
#else
static void commit(void *p, size_t n) {}
#ifndef MAP_NORESERVE           /* the default on FreeBSD */
#define MAP_NORESERVE 0
#endif
static void *reserve(size_t n) {
  void *p = mmap(0, n, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) p = 0;
#endif
  if (!p) pml_abort("cannot reserve memory");
  return p;
}

/* Save the registers and the stack pointer in [*from], and continue from [to]. */
API void pml_switch(void **from, void *to);
#if defined(__x86_64__)
#ifdef _WIN32
/* Windows also knows the first address of the stack, the last one that is committed, and
   the last one. */
#define SAVED 11              /* words in a new stack, which must be aligned */
#define RETURN 9              /* position of the return address */
#define SAVE_LIMITS "push %gs:8\npush %gs:16\npush %gs:0x1478\n"
#define SET_LIMITS "pop %gs:0x1478\npop %gs:16\npop %gs:8\n"
#else
#define SAVED 8
#define RETURN 6
#define SAVE_LIMITS
#define SET_LIMITS
#endif
__asm__(".text\n.globl " NAME("pml_switch") "\n" NAME("pml_switch") ":\n"
        "push %rbp\npush %rbx\npush %r12\npush %r13\npush %r14\npush %r15\n"
        SAVE_LIMITS "mov %rsp, (%rdi)\nmov %rsi, %rsp\n" SET_LIMITS
        "pop %r15\npop %r14\npop %r13\npop %r12\npop %rbx\npop %rbp\nret\n");
#else
#define SAVED 20
#define RETURN 1
__asm__(".text\n.globl " NAME("pml_switch") "\n" NAME("pml_switch") ":\n"
        "sub sp, sp, #160\nstp x29, x30, [sp]\n"
        "stp x19, x20, [sp, #16]\nstp x21, x22, [sp, #32]\n"
        "stp x23, x24, [sp, #48]\nstp x25, x26, [sp, #64]\nstp x27, x28, [sp, #80]\n"
        "stp d8, d9, [sp, #96]\nstp d10, d11, [sp, #112]\n"
        "stp d12, d13, [sp, #128]\nstp d14, d15, [sp, #144]\n"
        "mov x9, sp\nstr x9, [x0]\nmov sp, x1\n"
        "ldp x19, x20, [sp, #16]\nldp x21, x22, [sp, #32]\n"
        "ldp x23, x24, [sp, #48]\nldp x25, x26, [sp, #64]\nldp x27, x28, [sp, #80]\n"
        "ldp d8, d9, [sp, #96]\nldp d10, d11, [sp, #112]\n"
        "ldp d12, d13, [sp, #128]\nldp d14, d15, [sp, #144]\n"
        "ldp x29, x30, [sp], #160\nret\n");
#endif

/* A stack where [f] starts. Recursive functions may need a lot of memory. */
#define STACK ((size_t)16 << 30)
static void *new_stack(void (*f)(void)) {
  char *p = reserve(STACK);
  word *sp = (word *)(p + STACK) - SAVED;
#ifdef _WIN32
  /* the system commits the next pages when the program reaches the guard */
  char *limit = p + STACK - (64 << 10);
  DWORD old;
  commit(limit - 4096, (64 << 10) + 4096);
  VirtualProtect(limit - 4096, 4096, PAGE_READWRITE | PAGE_GUARD, &old);
  sp[0] = (word)p;
  sp[1] = (word)limit;
  sp[2] = (word)(p + STACK);
#endif
  sp[RETURN] = (word)f;
  return sp;
}

/* Leave the stack of the thread, and never come back. */
static _Noreturn void start(void (*f)(void)) {
  void *old;
  pml_switch(&old, new_stack(f));
  __builtin_unreachable();
}
