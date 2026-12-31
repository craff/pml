// The time.
include lib.bool
include lib.uint64

// The number of seconds since the first of January 1970: see lib/date.pml.
extern "time.h stdint.h" val c_date : ∀u∈uint64, {} ⇒ꜝ uint64 = "(uint64_t)time(0) + u"
val seconds : {} ⇒ꜝ uint64 = fun _ { c_date 0u64 {} }

#if windows
extern "winsock2.h" val c_now : ∀u∈uint64, {} ⇒ꜝ uint64 = "GetTickCount64() + u"
#else
extern "time.h stdint.h" val c_now : ∀u∈uint64, {} ⇒ꜝ uint64 =
  "({ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); (uint64_t)t.tv_sec * 1000 + (uint64_t)t.tv_nsec / 1000000 + u; })"
#endif
// Milliseconds from an unknown date: this never goes back.
val now : {} ⇒ꜝ uint64 = fun _ { c_now 0u64 {} }
