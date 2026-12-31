// A task that waits for too long gets an error, and the other ones go on.
include lib.bool
include lib.uint64
include lib.uint64_order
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

val test : bool ⇒ {} = fun b { if b { print "ok\n" } else { print "error\n" } }

val read_one : out → connection → fails⟨task_error⟩ →ꜝ out = fun out c fail {
  let r = read_some out c 10u64 fail; test (r.count =? 5u64); r.out }
val late : task_error →ꜝ out = fun e { test (e.error.code =?ᵢ₃₂ late_error.code); e.out }
val failed : task_error →ꜝ out = fun e { test false; e.out }

// The first client says nothing. The second one speaks after the first one was given up.
val main : {} =
  try fail {
    let p = new_poll fail; let l = listen { ip = localhost, port = 0u16 } fail; let port = port_of l fail;
    let s1 = connect { ip = localhost, port = port } fail; let s2 = connect { ip = localhost, port = port } fail;
    let c1 = new_connection p s1 1u64 fail; let c2 = new_connection p s2 2u64 fail; let l = new_connection p l 3u64 fail;
    let c1 = { c1 with patience = 200u64 }; let before = now {};
    run p 0u64 (fun out {
      let out = fork out (fun out { let out = attempt out (fun out fail { read_one out c2 fail }) failed; finish out });
      let out = attempt out (fun out fail { read_one out c1 fail }) late;
      let d = now {} - before; test (200u64 ≤ d && d < 5000u64);
      let stop : fails⟨task_error⟩ = fun e { fail e.error };
      let out = ready out l Receive stop;
      case accept l.socket fail { Later → test false | Done[_] → {} };
      case accept l.socket fail {
        Later   → test false; finish out
        Done[s] →
          let c = new_connection p s 4u64 fail; let m : str = "hello"; let n = length m; use leq_refl64 n;
          let out = send_all out c m n {} stop; finish out } }) fail;
    close_poll p; print "ok\n" }
  with e { print_str (error_name e) }
