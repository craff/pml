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
