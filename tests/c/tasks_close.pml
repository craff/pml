// Three tasks wait for the same connection, which is then closed: each of them gets an error, and the other tasks
// go on.
include lib.bool
include lib.list
include lib.uint64
include lib.uint16
include lib.uint32
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.socket
include lib.poll
include lib.scheduler
include lib.tasks

val read_one : out → connection → fails⟨task_error⟩ →ꜝ out = fun out c fail {
  let r = read_some out c 10u64 fail; print "error\n"; r.out }
val failed : task_error →ꜝ out = fun e { print "ok\n"; e.out }
val reader : connection ⇒ (out →ꜝ ∀x:ο, x) = fun c {
  fun out { let out = attempt out (fun out fail { read_one out c fail }) failed; finish out } }

val main : {} =
  try fail {
    let p = new_poll fail; let l = listen { ip = localhost, port = 0u16 } fail; let port = port_of l fail;
    let s = connect { ip = localhost, port = port } fail; let c = new_connection p s 1u64 fail;
    run p 0u64 (fun out {
      let out = fork out (reader c); let out = fork out (reader c); let out = fork out (reader c);
      let out = close_connection out c;
      print "ok\n"; finish out }) fail;
    close_socket l; close_poll p; print "ok\n" }
  with e { print_str (error_name e) }
