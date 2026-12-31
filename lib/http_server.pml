// A server for HTTP/1.1, with one thread and one task for each client. The pages and the files that it gives are
// chosen by a function on the requests.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_order
include lib.uint64_rec
include lib.uint8
include lib.uint16
include lib.int32
include lib.array
include lib.string
include lib.chars
include lib.error
include lib.file
include lib.socket
include lib.poll
include lib.scheduler
include lib.tasks
include lib.http

// The bytes of [text] from [first] to [last - 1] are received, and not used yet.
type input = { text : str ; first : uint64 ; last : uint64 }
val max_header : uint64 = 16384u64

type header = [ Header of { input : input ; stop : uint64 ; out : out }
              ; Long of out
              ; End of out ]

// Wait for a whole header. There is none in the bytes before [from].
val rec read_header : ∀o, sized64⟨o⟩ ⇒ out → connection → input → uint64 → fails⟨task_error⟩ →ꜝ header =
  fun k out c i from fail {
    let found : option⟨uint64⟩ =
      if from + 3u64 < i.last { header_end (sized (i.last - from - 3u64)) i.text from } else { None };
    case found {
      Some[stop] → Header[{ input = i, stop = stop, out = out }]
      None       →
        let n = i.last - i.first;
        if max_header ≤ n { Long[out] } else {
          case k {
            0u64     → Long[out]
            k + 1u64 →
              let r = read_some out c 8192u64 fail;
              if r.count =? 0u64 { End[r.out] } else {
                let all : input =
                  if n =? 0u64 { { text = r.buffer, first = 0u64, last = r.count } } else {
                    { text = concat (text i.text i.first i.last :: text r.buffer 0u64 r.count :: []), first = 0u64, last = n + r.count } };
                read_header k r.out c all (if n < 3u64 { 0u64 } else { n - 3u64 }) fail } } } } }

val send_page : out → connection → bool → bool → response → fails⟨task_error⟩ →ꜝ out = fun out c only keep r fail {
  let s = write_response only keep r; let n = length s; use leq_refl64 n; send_all out c s n {} fail }

// Send [n] bytes of a file. If it has less of them, the connection must be closed: the client waits for the others.
val rec send_file : ∀o, sized64⟨o⟩ ⇒ out → connection → fd → uint64 → fails⟨task_error⟩ →ꜝ out = fun k out c f n fail {
  if n =? 0u64 { out } else {
    let t : str = array_make 0u64 (if n < 65536u64 { n - 1u64 } else { 65535u64 }) 0u8; let size = length t; use whole_room t;
    let r = read f t 0u64 size {} (fun e { fail { error = e, out = out } });
    let u = r.buffer; let m : uint64 = if r.count < n { r.count } else { n };
    let stop : io_error = { code = 0i32 };
    if m =? 0u64 { fail { error = stop, out = out } } else {
      case k {
        0u64     → fail { error = stop, out = out }
        k + 1u64 →
          if m ≤ length u { let out = send_all out c u m {} fail; send_file k out c f (n - m) fail }
          else { fail { error = stop, out = out } } } } } }

val respond : out → connection → request → answer → fails⟨task_error⟩ →ꜝ out = fun out c q a fail {
  case a {
    Page[r] → send_page out c q.only_header q.keep r fail
    File[a] →
      let opened = catch_io (fun fail { some (open_read (concat (a.root :: a.path :: [])) fail) }) (fun e { None });
      case opened {
        None    → send_page out c q.only_header q.keep (error_page 404u64) fail
        Some[f] →
          let close_and_fail : fails⟨task_error⟩ = fun e { close_file f; fail e };
          let size = catch_io (fun fail { some (file_size f fail) }) (fun e { None });
          let out =
            case size {
              None    → send_page out c q.only_header q.keep (error_page 404u64) close_and_fail
              Some[n] →
                let h = write_header q.keep 200u64 (kind_of a.path) n; let l = length h; use leq_refl64 l;
                let out = send_all out c h l {} close_and_fail;
                if q.only_header { out } else { send_file (sized 18446744073709551615u64) out c f n close_and_fail } };
          close_file f; out } } }

// The requests of a client, until it closes the connection.
val rec serve_client : ∀o, sized64⟨o⟩ ⇒ out → connection → (request ⇒ answer) → input → fails⟨task_error⟩ →ꜝ out =
  fun k out c handler i fail {
    case k {
      0u64     → out
      k + 1u64 →
        case read_header (sized (max_header + 1u64)) out c i i.first fail {
          End[out]  → out
          Long[out] → send_page out c false false (error_page 431u64) fail
          Header[h] →
            let i = h.input;
            case parse i.text i.first h.stop {
              Refused[s] → send_page h.out c false false (error_page s) fail
              Request[q] →
                let out = respond h.out c q (handler q) fail;
                if q.keep { serve_client k out c handler { i with first = h.stop } fail } else { out } } } } }

val client_task : connection ⇒ (request ⇒ answer) ⇒ task = fun c handler {
  fun out {
    let none : input = { text = "", first = 0u64, last = 0u64 };
    let out = catch_io (fun fail { serve_client (sized 18446744073709551615u64) out c handler none fail }) (fun e { e.out });
    end_sending c.socket; let out = close_connection out c; out Done } }

// Accept the clients, at most [k]. The number of the first one is [who]. An error is the one of a client, or there
// are too many of them: the other ones go on. A client that sends or receives nothing for [patience] milliseconds is
// forgotten.
val rec serve_from : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → uint64 → (request ⇒ answer) → fails⟨task_error⟩ →ꜝ out =
  fun k out l who patience handler fail {
    case k {
      0u64     → out
      k + 1u64 →
        let r = catch_io (fun fail { accept l.socket fail }) (fun e { Later });
        case r {
          Later   → let out = ready out l Receive fail; serve_from k out l who patience handler fail
          Done[s] →
            let c = catch_io (fun fail { some (new_connection l.poll s who fail) }) (fun e { close_socket s; None });
            case c {
              None    → serve_from k out l (who + 1u64) patience handler fail
              Some[c] → let c = { c with patience }; let out = fork out (client_task c handler); serve_from k out l (who + 1u64) patience handler fail } } } }

// The port 0 is chosen by the system: [started] receives the port, before the first client.
val serve : address ⇒ uint64 ⇒ uint64 ⇒ (uint16 →ꜝ {}) ⇒ (request ⇒ answer) ⇒ fails⟨io_error⟩ →ꜝ {} = fun a clients patience started handler fail {
  let p = new_poll fail; let s = listen a fail; started (port_of s fail);
  let l = new_connection p s 0u64 fail;
  run p (fun out {
    let out = serve_from (sized clients) out l 1u64 patience handler (fun e { fail e.error }); out Done }) fail;
  close_socket s; close_poll p }
