# Calling C from PML

A design, before the code. **Decided** comes from the author, **proposed** waits for his answer. The syntax of
the examples does not exist yet.

It is made at the same time as two programs that need different things from C:

| | PMLHttp (web server) | PMLSurf (graphical interface) |
|---|---|---|
| Values | file descriptors, `errno`, flags | opaque pointers that must be freed, structures |
| Memory | C writes in our buffers | C reads large arrays, sometimes after the call |
| Time | everything goes through `epoll` | short calls, on the first thread only |
| C calls PML | no | yes, on some systems |

**Order (proposed)**: read a file, then one page served and one triangle drawn at the same time. The
interface is fixed only after these two.

## Decided

- No stubs: nobody writes C between PML and the function.
- The type of the C function is not written by hand.
- A definition may depend on the system: Linux, macOS, FreeBSD and Windows from the beginning.

## 1. Name a function

**Proposed**

```
extern "unistd.h" {
  val c_read : read
  val c_open : open
}
extern "fcntl.h" { val o_rdonly : O_RDONLY }
```

The compiler runs clang on the header, and finds (this works with clang 18):

```
epoll_wait : int (int, struct epoll_event *, int, int)
O_RDONLY = 0, EAGAIN = 11
```

It gives a type that says exactly what C says, and nothing more:

| C | PML |
|---|---|
| `int`, `long`, `size_t`, `uint8_t`… | `int32`, `int64`, `uint64`, `uint8`… for this system |
| `double`, `float` | `float64`, `float32` |
| `T *` for an unknown `T` | `pointer⟨T⟩`, that a program can only pass and compare to `NULL` |
| `uint8_t *`, `void *` for a buffer | an array, see 3 |
| `struct` | a record with the same names |
| a macro that is a constant | a value |

For the call, the compiler writes a small C function, and gives it to clang with the runtime. clang follows
the rules of the system for the structures, and the function disappears when it is inlined.

## 2. Say more than C

The type of C is not enough: nothing says that the size is at most the one of the buffer. So the library gives
a second type, which is an axiom about C:

```
val read : ∀t∈array⟨uint64,uint8⟩, ∀n∈uint64, fd ⇒ n ≤ array_size t → …
```

**Proposed**
- Only the file that names the C function can use it with the type of C. The other files see the second type.
- `pml --axioms file.pml` lists all the axioms that a program uses, with those about C apart.
- An axiom about C is tested as the ones about floats: random arguments, and the real function.

**The result is unknown.** `read` called twice gives two results, so it is not a function for the proofs. It has
an effect, as `print`. What can be proved is "for all the results": see the scheduler in
[PROJECT.md](PROJECT.md), section 2.

## 3. Memory

The collector moves the blocks of the minor heap. It does not move the arrays that are in the major heap.

**Proposed**
- C *reads* an array: the array is given as it is, for a short call. 
- C *writes* in an array: for PML this is an update. The function takes the array and gives it back, and the
  compiler refuses the program if the old one is read after. No new rule is needed:

  ```
  let r = read fd t n;      // r.buffer is the same block as t
  … r.buffer … r.count      // t can not be used any more
  ```
- C *keeps* the array after the call (the graphics card, completion ports of Windows, `io_uring`): the array is
  given away, and comes back with the event that says that C has finished. This is the same update, cut in
  two.
- An opaque pointer is freed by hand, with a type that prevents using it after: here also, an update.
  The collector does not do it, because the moment matters (a socket, a window).

## 4. Waiting

**Decided**: a program never waits in a call to C. Everything goes through `epoll`, `kqueue` or the completion
ports. So all the calls are short, and there is nothing to write about it.

Only the function that waits for events is special: the thread first tells the collector that it does not touch
the heap, so a collection does not wake the threads that wait. They are woken by an `eventfd` (Linux, FreeBSD),
`EVFILT_USER` (macOS) or `PostQueuedCompletionStatus` (Windows), only when there is something to do.

What does not fit:
- **Files.** `epoll` refuses an ordinary file, and `read` waits for the disk. **Proposed**: a thread reads, and says
  by the `eventfd` that it has finished. The program sees an event like the others. `io_uring` does this without a
  thread, but only on Linux, and it is often forbidden in containers. It can come later behind the same function.
- **Names of machines.** `getaddrinfo` waits. The protocol is simple, on a socket: in PML.
- **The graphics card.** The end of a drawing is a file descriptor on Linux, and an event on Windows.

## 5. C calls PML

Windows needs one function to receive the events of a window, and macOS gives its events to objects.

**Proposed**
- Avoid it when we can: a library such as SDL already gives a queue of events, that a program reads.
- If we need it: only a closed function of PML, whose types are the ones of 1. It can not capture its
  continuation below the C code: `delim` around it, which the effects already check.

## 6. Several systems

**Proposed**: one file for each system with the same names, and the compiler chooses:

```
lib/system/poll.linux.pml      epoll
lib/system/poll.bsd.pml        kqueue: macOS and FreeBSD
lib/system/poll.windows.pml    completion ports
```

- An interface file (PROJECT.md, section 6) says what the three have in common. The continuous integration checks
  each of them on its system.
- The types of C can not be found for another system without its headers, so only the version for this
  system is checked here.

**Before that**, the runtime of PML has to run on these systems. It is only tested on Linux: the memory
(`mmap`), the threads (`pthread`), and the stacks of the tasks.

## Example: read a file

```
extern "fcntl.h"  { val c_open : open ; val o_rdonly : O_RDONLY }
extern "unistd.h" { val c_read : read ; val c_close : close }

type chunk⟨n:τ⟩ = { buffer : array⟨uint64,uint8⟩ ; count : (∃c, c∈(uint64 | c ≤ n)) }

// The laws of C: at most n bytes are written.
val read : ∀n∈uint64, fd → ∀t∈array⟨uint64,uint8⟩, n ≤ array_size t ⇒ result⟨error,chunk⟨n⟩⟩
```

## Questions

1. The second type (section 2): next to the name of the function in `extern`, or in an ordinary `val` as here?
2. Is an effect of its own needed for C (`Extern`), or is the one of `print` enough?
3. Files: a thread that reads, or a `read` that waits at first?
4. Files with the name of the system, or a test inside a file?
5. Must a program be typed on a machine without clang? The types that were found could be written in the
   `.pmi`.
