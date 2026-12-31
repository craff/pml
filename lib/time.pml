// The time which has passed, in milliseconds from an unknown date: it never goes back.
include lib.bool
include lib.uint64

#if windows
extern "winsock2.h" val c_now : ∀u∈uint64, {} ⇒ꜝ uint64 = "GetTickCount64() + u"
#else
extern "time.h stdint.h" val c_now : ∀u∈uint64, {} ⇒ꜝ uint64 =
  "({ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); (uint64_t)t.tv_sec * 1000 + (uint64_t)t.tv_nsec / 1000000 + u; })"
#endif
val now : {} ⇒ꜝ uint64 = fun _ { c_now 0u64 {} }
