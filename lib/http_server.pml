// A server for HTTP/1.1, with one task for each client. The pages and the files that it gives are
// chosen by a function on the requests.
include lib.bool
include lib.nat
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
include lib.time
include lib.date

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

val date_line : {} ⇒ꜝ str = fun _ { let n = seconds {}; concat ("\r\nDate: " :: date_text n :: []) }
val send_page : out → connection → bool → bool → response → fails⟨task_error⟩ →ꜝ out = fun out c only keep r fail {
  let d = date_line {}; let r = { r with more = concat (d :: r.more :: []) };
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

// There is no file [name]. The address of a directory needs a '/' at the end, for the links in its page.
val no_file : request ⇒ str →ꜝ response = fun q name {
  let slash : bool = at q.path (length q.path - 1u64) =?₈ '/';
  if slash { error_page 404u64 } else {
  if is_directory name {
    redirect (concat (q.target :: "/" :: (if length q.query =? 0u64 { "" } else { "?" }) :: q.query :: []))
  } else { error_page 404u64 } } }

// Send a header, and [size] bytes of a file.
val send_part : out → connection → request → str → fd → uint64 → uint64 → str → fails⟨task_error⟩ →ꜝ out =
  fun out c q name f status size more fail {
    let h = write_header q.keep status (kind_of name) size more; let l = length h; use leq_refl64 l;
    let out = send_all out c h l {} fail;
    if q.only_header || status =? 304u64 { out } else { send_file (sized 18446744073709551615u64) out c f size fail } }

// Send a file of [n] bytes, or the part that the client wants, except if it already has the file.
val send_whole : out → connection → request → str → fd → uint64 → fails⟨task_error⟩ →ꜝ out = fun out c q name f n fail {
  let d = date_line {}; let changed = file_date f; let date = date_text changed; let same = str_equal q.since date;
  let ranges : bool = if q.only_header || same { false } else { length q.same_date =? 0u64 || str_equal q.same_date date };
  let part : part⟨n⟩ = if ranges { part_of q.range n } else { Whole };
  let more = concat (d :: "\r\nLast-Modified: " :: date :: "\r\nAccept-Ranges: bytes" :: []);
  case part {
    Whole   → send_part out c q name f (if same { 304u64 } else { 200u64 }) n more fail
    Outside → send_part out c q name f 416u64 0u64 (concat (more :: "\r\nContent-Range: bytes */" :: decimal n :: [])) fail
    Part[p] →
      seek f p.from (fun e { fail { error = e, out = out } });
      let last = p.from + (p.size - 1u64);
      let more = concat (more :: "\r\nContent-Range: bytes " :: decimal p.from :: "-" :: decimal last :: "/" :: decimal n :: []);
      send_part out c q name f 206u64 p.size more fail } }

val respond : out → connection → request → answer → fails⟨task_error⟩ →ꜝ out = fun out c q a fail {
  case a {
    Page[r] → send_page out c q.only_header q.keep r fail
    File[a] →
      let name = concat (a.root :: a.path :: []);
      case catch_io (fun fail { some (open_read name fail) }) (fun e { None }) {
        None    → send_page out c q.only_header q.keep (no_file q name) fail
        Some[f] →
          case catch_io (fun fail { some (file_size f fail) }) (fun e { None }) {
            None    → close_file f; send_page out c q.only_header q.keep (no_file q name) fail
            Some[n] → let out = send_whole out c q name f n (fun e { close_file f; fail e }); close_file f; out } } } }

// The [n] bytes that follow. The pieces that are already received are in [l], the last one first.
val rec read_body : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → list⟨str⟩ → fails⟨task_error⟩ →ꜝ { body : str ; out : out } =
  fun k out c n l fail {
    if n =? 0u64 { { body = concat (rev l), out = out } } else {
      let r = read_some out c (if n < 65536u64 { n } else { 65536u64 }) fail; let stop : io_error = { code = 0i32 };
      // the client is gone
      if r.count =? 0u64 || n < r.count { fail { error = stop, out = r.out } } else {
        case k {
          0u64     → fail { error = stop, out = r.out }
          k + 1u64 → let l : list⟨str⟩ = text r.buffer 0u64 r.count :: l; read_body k r.out c (n - r.count) l fail } } } }

// The request with its body, of which some bytes may be in [i] from the position [stop].
type whole = { request : request ; input : input ; out : out }
val whole_request : out → connection → request → input → uint64 → fails⟨task_error⟩ →ꜝ whole = fun out c q i stop fail {
  let there = i.last - stop;
  if q.size ≤ there {
    { request = { (q : request) with body = text i.text stop (stop + q.size) }, input = { i with first = stop + q.size }, out = out }
  } else {
    let m : str = "HTTP/1.1 100 Continue\r\n\r\n"; let n = length m; use leq_refl64 n;
    let out = if q.ask { send_all out c m n {} fail } else { out };
    let r = read_body (sized q.size) out c (q.size - there) (text i.text stop i.last :: []) fail;
    { request = { (q : request) with body = r.body }, input = { text = "", first = 0u64, last = 0u64 }, out = r.out } } }

// A client that sends or receives nothing for [patience] milliseconds is forgotten, and one that takes more time to send a
// whole header too. The body of a request has at most [max_body] bytes.
type limits = { patience : uint64 ; max_body : uint64 }

// The requests of a client, until it closes the connection.
val rec serve_client : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → (request ⇒ answer) → input → fails⟨task_error⟩ →ꜝ out =
  fun k out c max_body handler i fail {
    case k {
      0u64     → out
      k + 1u64 →
        let quick = hurry c;
        case read_header (sized (max_header + 1u64)) out quick i i.first fail {
          End[out]  → out
          Long[out] → send_page out c false false (error_page 431u64) fail
          Header[h] →
            let i = h.input;
            case parse i.text i.first h.stop {
              Refused[s] → send_page h.out c false false (error_page s) fail
              Request[q] →
                if max_body < q.size { send_page h.out c false false (error_page 413u64) fail } else {
                  let w = whole_request h.out c q i h.stop fail; let q = w.request;
                  let out = respond w.out c q (handler q) fail;
                  if q.keep { serve_client k out c max_body handler w.input fail } else { out } } } } } }

val client_task : connection ⇒ uint64 ⇒ (request ⇒ answer) ⇒ task = fun c max_body handler {
  fun out {
    let none : input = { text = "", first = 0u64, last = 0u64 };
    let out = catch_io (fun fail { serve_client (sized 18446744073709551615u64) out c max_body handler none fail }) (fun e { e.out });
    end_sending c.socket; let out = close_connection out c; out Done } }

// Accept the clients, at most [k]. The number of the first one is [who]. An error is the one of a client, or there
// are too many of them: the other ones go on.
val rec serve_from : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → limits → (request ⇒ answer) → fails⟨task_error⟩ →ꜝ out =
  fun k out l who limits handler fail {
    case k {
      0u64     → out
      k + 1u64 →
        let r = catch_io (fun fail { accept l.socket fail }) (fun e { Later });
        case r {
          Later   → let out = ready out l Receive fail; serve_from k out l who limits handler fail
          Done[s] →
            let c = catch_io (fun fail { some (new_connection l.poll s who fail) }) (fun e { close_socket s; None });
            case c {
              None    → serve_from k out l (who + 1u64) limits handler fail
              Some[c] → let c = { (c : connection) with patience = limits.patience };
                        let out = fork out (client_task c limits.max_body handler);
                        // the other threads can take the next client
                        let out = ready out l Receive fail;
                        serve_from k out l (who + 1u64) limits handler fail } } } }

// One thread: it has its own scheduler. The result is the error that stops it, if there is one.
val worker : socket ⇒ uint64 ⇒ limits ⇒ (request ⇒ answer) ⇒ꜝ option⟨io_error⟩ = fun s clients limits handler {
  delim { catch_io (fun fail {
    let p = new_poll fail; let l = new_connection p s 0u64 fail;
    run p (fun out {
      let out = serve_from (sized clients) out l 1u64 limits handler (fun e { fail e.error }); out Done }) fail;
    close_poll p; None }) (fun e { some e }) } }
val rec workers : nat ⇒ socket ⇒ uint64 ⇒ limits ⇒ (request ⇒ answer) ⇒ꜝ option⟨io_error⟩ = fun n s clients limits handler {
  case n {
    0    → None
    S[n] →
      let x = parallel { worker s clients limits handler }; let y = workers n s clients limits handler;
      case force x { None → y | Some[e] → some e } } }

// With [n + 1] threads: each of them accepts at most [clients] clients. The port 0 is chosen by the system: [started]
// receives the port, before the first client.
val serve : address ⇒ nat ⇒ uint64 ⇒ limits ⇒ (uint16 →ꜝ {}) ⇒ (request ⇒ answer) ⇒ fails⟨io_error⟩ →ꜝ {} =
  fun a n clients limits started handler fail {
    let s = listen a fail; started (port_of s fail);
    let r = workers S[n] s clients limits handler; close_socket s;
    case r { None → {} | Some[e] → fail e } }
