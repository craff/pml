// The program sends a signal to itself: it is only remembered, and it asks the stop of the tasks.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint16
include lib.int32
include lib.array
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.socket
include lib.poll
include lib.time
include lib.scheduler
include lib.tasks
include lib.interrupt
include lib.stop

#if windows
val interrupts : bool = false
extern "stdlib.h" val send_signal : {} ⇒ꜝ int32 = "0"
#else
val interrupts : bool = true
extern "signal.h" val send_signal : {} ⇒ꜝ int32 = "raise(SIGTERM)"
#endif

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }
val main : {} =
  try fail {
    let stop = new_stop fail; test (not (is_interrupted {})); stop_on_interrupt stop;
    let asked : bool ⇒ out →ꜝ out = fun b out { let r = is_asked out stop; test (if b { r.stop } else { not r.stop }); r.out };
    let p = new_poll fail;
    run p 0u64 (fun out {
      let out = asked false out;
      if interrupts { let _ = send_signal {}; {} } else { ask_stop stop };
      finish (asked true out) }) fail;
    close_poll p; if interrupts { test (is_interrupted {}) } else { print "ok\n" };
    close_stop stop }
  with e { print_str (error_name e) }
