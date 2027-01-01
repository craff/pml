// A server that sends back what it receives, and a hundred clients, on one thread.
include lib.bool
include lib.list
include lib.uint64
include lib.int32
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.uint8
include lib.uint16
include lib.uint32
include lib.array
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.socket
include lib.poll
include lib.scheduler
include lib.tasks

val rec echo : ∀o, sized64⟨o⟩ ⇒ out → connection → fails⟨task_error⟩ →ꜝ out = fun k out c fail {
  let r = read_some out c 100u64 fail; let u = r.bytes; let n = r.count; let out = r.out;
  if n =? 0u64 { close_socket c.socket; out } else {
    if n ≤ length u {
      let out = send_all out c u n {} fail;
      case k { 0u64 → out | k + 1u64 → echo k out c fail } }
    else { out } } }

// The clients 1 to [nb] have the numbers 2 to nb+1, and the server uses the next ones.
val rec wait_client : ∀o, sized64⟨o⟩ ⇒ out → connection → fails⟨io_error⟩ → fails⟨task_error⟩ →ꜝ { socket : socket ; out : out } =
  fun k out l stop fail {
    case accept l.socket stop {
      Done[s] → { socket = s, out = out }
      Later   →
        let out = ready out l Receive fail;
        case k { 0u64 → stop { code = 0i32 } | k + 1u64 → wait_client k out l stop fail } } }
val rec server : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → fails⟨io_error⟩ → fails⟨task_error⟩ →ꜝ out = fun k out l who stop fail {
  case k {
    0u64     → out
    k + 1u64 →
      let r = wait_client (sized 1000000u64) out l stop fail; let c = new_connection l.poll r.socket who stop;
      let out = fork r.out (fun out { let out = echo (sized 1000u64) out c fail; finish out });
      server k out l (who + 1u64) stop fail } }

val client : out → poll → uint16 → uint64 → fails⟨io_error⟩ → fails⟨task_error⟩ →ꜝ out = fun out p port who stop fail {
  let s = connect { ip = localhost, port = port } stop; let c = new_connection p s who stop;
  let out = ready out c Send fail; connected s stop;
  let m : str = "hello"; let n = length m; use leq_refl64 n;
  let out = send_all out c m n {} fail;
  let r = read_some out c 100u64 fail;
  if r.count =? 5u64 { print "ok\n" } else { print "error\n" };
  close_socket s; r.out }

val rec clients : ∀o, sized64⟨o⟩ ⇒ out → poll → uint16 → fails⟨io_error⟩ → fails⟨task_error⟩ →ꜝ out = fun k out p port stop fail {
  case k {
    0u64     → out
    k + 1u64 →
      let who = k.int + 2u64;
      let out = fork out (fun out { let out = client out p port who stop fail; finish out });
      clients k out p port stop fail } }

val main : {} =
  try fail {
    let p = new_poll fail; let l = listen { ip = localhost, port = 0u16 } fail; let port = port_of l fail;
    let l = new_connection p l 1u64 fail;
    let stop : fails⟨task_error⟩ = fun e { fail e.error };
    run p 0u64 (fun out {
      // the server waits before the first client
      let out = fork out (fun out { let out = server (sized 100u64) out l 1000u64 fail stop; finish out });
      let out = clients (sized 100u64) out p port fail stop; finish out }) fail }
  with e { print_str (error_name e) }
