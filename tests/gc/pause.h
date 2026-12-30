/* Random pauses before the atomic accesses of the runtime: see stress.sh. The thread of
   the major GC, which has no heap, and the private collections are slower: more things
   happen at the same time. */
#include <sched.h>
#include <unistd.h>
#define GC_TEST 1
#define PAUSE() random_pause(!self.start || self.private)
static __attribute__((noinline)) void random_pause(int slow) {
  static __thread unsigned long r;
  if (!r) r = (unsigned long)&r * 2654435761u ^ getpid();
  r ^= r << 13; r ^= r >> 7; r ^= r << 17;
  unsigned n = r % 2000;
  if (n < (slow ? 100 : 4)) usleep(r % 60);
  else if (n < 24) sched_yield();
}

/* The pages of the major heap are where the bits 32 to 35 of the addresses are not 0: the address
   of a moved block, which is in its header, must not be read as a header. */
#include <stdlib.h>
#include <sys/mman.h>
static void *high_page(size_t size) {
  static __thread char *next, *end;
  if (next == end) {
    size_t all = 1 << 24;
    void *hint = (void *)(0x7f0900000000 + ((unsigned long)getpid() << 24 & 0xf0000000));
    next = mmap(hint, all, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (next == MAP_FAILED) return 0;
    end = next + all;
  }
  next += size;
  return next - size;
}
#define aligned_alloc(align, size) high_page(size)
