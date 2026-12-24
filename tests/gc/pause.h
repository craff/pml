/* Random pauses before the atomic accesses of the runtime: see llvm.sh. */
#include <sched.h>
#include <unistd.h>
#define GC_TEST 1
#define PAUSE() random_pause()
static __attribute__((noinline)) void random_pause(void) {
  static __thread unsigned long r;
  if (!r) r = (unsigned long)&r * 2654435761u ^ getpid();
  r ^= r << 13; r ^= r >> 7; r ^= r << 17;
  unsigned n = r % 5000;
  if (n < 4) usleep(r % 60);
  else if (n < 24) sched_yield();
}
