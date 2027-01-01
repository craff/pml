// The program sends a signal to itself: it is only remembered, and it asks the stop of a server.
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
include lib.scheduler
include lib.interrupt
include lib.stop
include lib.http
include lib.http_server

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
    let stop = new_stop fail; let limits : limits = { patience = 1000u64, max_body = 0u64, idle = never };
    let service : service = { limits = limits, handler = fun q { Page[page "hello"] }, stop = stop };
    test (not (is_interrupted {})); stop_on_interrupt stop;
    let started = fun p { if interrupts { let _ = send_signal {}; {} } else { ask_stop stop } };
    serve { ip = localhost, port = 0u16 } 0 1000u64 service started fail;
    if interrupts { test (is_interrupted {}) } else { print "ok\n" };
    close_stop stop; print "ok\n" }
  with e { print_str (error_name e) }
