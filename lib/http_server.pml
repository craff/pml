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
include lib.int64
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
include lib.stop
include lib.date

val max_header : uint64 = 16384u64
// The buffer of a thread. A header is read and used without any copy, except when a part of it is late.
val buffer_size : uint64 = 65536u64

// Write [t] at the beginning of the buffer.
val put_back : out → str →ꜝ out = fun out t {
  let n = length t;
  if n =? 0u64 { out } else {
  { back = out.back, buffer = put_from (sized n) out.buffer 0u64 t 0u64, closing = out.closing } } }

// A header at the beginning of the buffer, which contains [last] bytes, and which ends before [stop].
type header = [ Header of { stop : uint64 ; last : uint64 ; out : out }
              ; Long of out
              ; End of out ]

// Wait for a whole header, after the bytes of [old]. There is none in the ones before [from]. When the server is
// closing, no other request is expected.
val rec read_header : ∀o, sized64⟨o⟩ ⇒ out → connection → str → uint64 → fails⟨task_error⟩ →ꜝ header =
  fun k out c old from fail {
    let n = length old; let out = put_back out old;
    let found : option⟨uint64⟩ = if from + 3u64 < n { header_end (sized (n - from - 3u64)) out.buffer from } else { None };
    case found {
      Some[next] → Header[{ stop = next, last = n, out = out }]
      None       →
        if max_header ≤ n { Long[out] } else {
          let r = receive_at out c n fail; let from = if n < 3u64 { 0u64 } else { n - 3u64 };
          case r.count {
            Later   →
              let out = r.out; if n =? 0u64 && out.closing { End[out] } else {
                let out = ready out c Receive fail;
                case k { 0u64 → Long[out] | k + 1u64 → read_header k out c old from fail } }
            Done[m] →
              if m =? 0u64 { End[r.out] } else {
                let out = r.out; let n = n + m;
                let found : option⟨uint64⟩ = if from + 3u64 < n { header_end (sized (n - from - 3u64)) out.buffer from } else { None };
                case found {
                  Some[next] → Header[{ stop = next, last = n, out = out }]
                  None       →
                    let old = text out.buffer 0u64 n;
                    case k { 0u64 → Long[out] | k + 1u64 → read_header k out c old from fail } } } } } } }

val date_line : {} ⇒ꜝ str = fun _ { let n = seconds {}; concat ("\r\nDate: " :: date_text n :: []) }
val send_page : out → connection → bool → bool → response → fails⟨task_error⟩ →ꜝ out = fun out c only keep r fail {
  let d = date_line {}; let r = { r with more = concat (d :: r.more :: []) };
  let s = write_response only keep r; let n = length s; use leq_refl64 n; send_all out c s n {} fail }

// Send the bytes of the buffer from [p] to [e - 1]. The ones that must wait are copied, as the other tasks use the buffer.
val rec send_buffer : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → uint64 → fails⟨task_error⟩ →ꜝ out = fun k out c p e fail {
  if e ≤ p { out } else {
    let b = out.buffer; let stop : io_error = { code = 0i32 }; let n = e - p;
    if room b p n {
      let r = c_send c.socket b p n {};
      if r <ᵢ₆₄ 0i64 {
        if must_wait r { let t = text b p e; let m = length t; use leq_refl64 m; send_all out c t m {} fail }
        else { fail { error = error_of r, out = out } }
      } else {
        case k { 0u64 → fail { error = stop, out = out } | k + 1u64 → send_buffer k out c (p + i64_to_u64 r) e fail } }
    } else { fail { error = stop, out = out } } } }

// The [l] first bytes of the buffer are sent, with the next bytes of a file, at most [n]: so a header and a small file
// are sent together. The result has the number of bytes of the file. If the file has less than [n] bytes, the connection
// must be closed: the client waits for the others.
type sent = { out : out ; count : uint64 }
val fill_and_send : out → connection → uint64 → fd → uint64 → fails⟨task_error⟩ →ꜝ sent = fun out c l f n fail {
  let b = out.buffer; let free = length b - l; let m : uint64 = if n < free { n } else { free }; let stop : io_error = { code = 0i32 };
  if room b l m {
    let r = c_read f b l m {}; let out = { back = out.back, buffer = r.t, closing = out.closing };
    let m = if r.result <ᵢ₆₄ 0i64 { 0u64 } else { i64_to_u64 r.result };
    if m =? 0u64 || n < m { fail { error = stop, out = out } } else {
      { out = send_buffer (sized 18446744073709551615u64) out c 0u64 (l + m) fail, count = m } }
  } else { fail { error = stop, out = out } } }

// Send [n] bytes of a file from the position [p], which is also where the next byte is read.
#if linux
val rec send_file : ∀o, sized64⟨o⟩ ⇒ out → connection → fd → uint64 → uint64 → fails⟨task_error⟩ →ꜝ out =
  fun k out c f p n fail {
    if n =? 0u64 { out } else {
      let stop : io_error = { code = 0i32 }; let e = c_send_file c.socket f p n {};
      case k {
        0u64     → fail { error = stop, out = out }
        k + 1u64 →
          if e <ᵢ₆₄ 0i64 {
            if must_wait e { let out = ready out c Send fail; send_file k out c f p n fail }
            else { fail { error = error_of e, out = out } }
          } else {
            let m = i64_to_u64 e;
            if m =? 0u64 { fail { error = stop, out = out } } else { send_file k out c f (p + m) (n - m) fail } } } } }
#else
val rec send_file : ∀o, sized64⟨o⟩ ⇒ out → connection → fd → uint64 → uint64 → fails⟨task_error⟩ →ꜝ out =
  fun k out c f p n fail {
    if n =? 0u64 { out } else {
      let stop : io_error = { code = 0i32 }; let r = fill_and_send out c 0u64 f n fail;
      case k {
        0u64     → fail { error = stop, out = r.out }
        k + 1u64 → send_file k r.out c f (p + r.count) (n - r.count) fail } } }
#endif

// The header [h], then [n] bytes of the file, from the position [p].
val send_filled : out → connection → str → fd → uint64 → uint64 → fails⟨task_error⟩ →ꜝ out = fun out c h f p n fail {
  let l = length h; let r = fill_and_send (put_back out h) c l f n fail;
  send_file (sized 18446744073709551615u64) r.out c f (p + r.count) (n - r.count) fail }
#if linux
// The system puts the header in the same packet as the first bytes of a big file.
val send_both : out → connection → str → fd → uint64 → uint64 → fails⟨task_error⟩ →ꜝ out = fun out c h f p n fail {
  let l = length h;
  if n + l ≤ length out.buffer { send_filled out c h f p n fail } else {
    use leq_refl64 l; use first_room h l {}; let r = c_send_before c.socket h 0u64 l {};
    let done = if r <ᵢ₆₄ 0i64 { 0u64 } else { i64_to_u64 r };
    let out = if done =? l { out } else { let t = text h done l; let m = length t; use leq_refl64 m; send_all out c t m {} fail };
    send_file (sized 18446744073709551615u64) out c f p n fail } }
#else
val send_both : out → connection → str → fd → uint64 → uint64 → fails⟨task_error⟩ →ꜝ out = send_filled
#endif

// There is no file [name]. The address of a directory needs a '/' at the end, for the links in its page.
val no_file : request ⇒ str →ꜝ response = fun q name {
  let slash : bool = at q.path (length q.path - 1u64) =?₈ '/';
  if slash { error_page 404u64 } else {
  if is_directory name {
    redirect (concat (q.target :: "/" :: (if length q.query =? 0u64 { "" } else { "?" }) :: q.query :: []))
  } else { error_page 404u64 } } }

// Send a header, and [size] bytes of a file from the position [p].
val send_part : out → connection → request → str → fd → uint64 → uint64 → uint64 → str → fails⟨task_error⟩ →ꜝ out =
  fun out c q name f status p size more fail {
    let h = write_header q.keep status (kind_of name) size more; let l = length h; use leq_refl64 l;
    if (q.only_header || status =? 304u64) || (size =? 0u64 || length out.buffer ≤ l) { send_all out c h l {} fail } else {
      let moved = if p =? 0u64 { 0i64 } else { c_seek f (i64_of_u64 p) {} }; let stop : io_error = { code = 0i32 };
      if moved <ᵢ₆₄ 0i64 { fail { error = stop, out = out } } else {
        send_both out c h f p size fail } } }

// Send a file of [n] bytes, or the part that the client wants, except if it already has the file.
val send_whole : out → connection → request → str → fd → uint64 → fails⟨task_error⟩ →ꜝ out = fun out c q name f n fail {
  let d = date_line {}; let changed = file_date f; let date = date_text changed; let same = str_equal q.since date;
  let ranges : bool = if q.only_header || same { false } else { length q.same_date =? 0u64 || str_equal q.same_date date };
  let part : part⟨n⟩ = if ranges { part_of q.range n } else { Whole };
  let more = concat (d :: "\r\nLast-Modified: " :: date :: "\r\nAccept-Ranges: bytes" :: []);
  case part {
    Whole   → send_part out c q name f (if same { 304u64 } else { 200u64 }) 0u64 n more fail
    Outside → send_part out c q name f 416u64 0u64 0u64 (concat (more :: "\r\nContent-Range: bytes */" :: decimal n :: [])) fail
    Part[p] →
      let last = p.from + (p.size - 1u64);
      let more = concat (more :: "\r\nContent-Range: bytes " :: decimal p.from :: "-" :: decimal last :: "/" :: decimal n :: []);
      send_part out c q name f 206u64 p.from p.size more fail } }

type opening = [ Opened of fd ; Refused_file of io_error ]
// A link is followed, even to a file outside of the directory.
val respond : out → connection → request → answer → fails⟨task_error⟩ →ꜝ out = fun out c q a fail {
  case a {
    Page[r] → send_page out c q.only_header q.keep r fail
    File[a] →
      let name = concat (a.root :: a.path :: []);
      let r : opening = catch_io (fun fail { Opened[open_regular name fail] }) (fun e { Refused_file[e] });
      case r {
        Refused_file[e] →
          send_page out c q.only_header q.keep (if is_no_file e { no_file q name } else { error_page 503u64 }) fail
        Opened[f]       →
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
          k + 1u64 → let l : list⟨str⟩ = text r.bytes 0u64 r.count :: l; read_body k r.out c (n - r.count) l fail } } } }

// The request with its body, and [rest], the bytes of the next request. Or the status of the error.
type whole = [ Whole of { request : request ; rest : str ; out : out }
             ; Failed of { status : uint64 ; out : out } ]

// The client waits for this before it sends the body.
val agree : out → connection → request → fails⟨task_error⟩ →ꜝ out = fun out c q fail {
  let m : str = "HTTP/1.1 100 Continue\r\n\r\n"; let n = length m; use leq_refl64 n;
  if q.ask { send_all out c m n {} fail } else { out } }

// The body when its size is known. Its first bytes may be in the buffer, from [stop] to [last - 1].
val sized_body : out → connection → request → uint64 → uint64 → fails⟨task_error⟩ →ꜝ whole = fun out c q stop last fail {
  let there = last - stop; let t = out.buffer;
  if q.size ≤ there {
    let end_body = stop + q.size; let body = text t stop end_body; let rest = text t end_body last;
    Whole[{ request = (if q.size =? 0u64 { q } else { { (q : request) with body } }), rest = rest, out = out }]
  } else {
    let first : list⟨str⟩ = text t stop last :: [];
    let out = agree out c q fail;
    let r = read_body (sized q.size) out (allow (hurry c) q.size) (q.size - there) first fail;
    Whole[{ request = { (q : request) with body = r.body }, rest = "", out = r.out }] } }

// Write the bytes of [old] at the beginning of the buffer, and wait for some others: now there are [last] of them. While
// this task waits, the other ones use the buffer.
val rec receive_more : ∀o, sized64⟨o⟩ ⇒ out → connection → str → fails⟨task_error⟩ →ꜝ { out : out ; last : uint64 } =
  fun k out c old fail {
    let n = length old; let out = put_back out old;
    let r = receive_at out c n fail; let stop : io_error = { code = 0i32 };
    case r.count {
      Later   →
        let out = ready r.out c Receive fail;
        case k { 0u64 → fail { error = stop, out = out } | k + 1u64 → receive_more k out c old fail }
      Done[m] → if m =? 0u64 { fail { error = stop, out = r.out } } else { { out = r.out, last = n + m } } } }

// The pieces of the body that are received are in [l], the last one first, with [n] bytes.
val rec read_pieces : ∀o, sized64⟨o⟩ ⇒ out → connection → request → uint64 → place → uint64 → uint64 → list⟨str⟩ → uint64
                      → fails⟨task_error⟩ →ꜝ whole =
  fun k out c q max_body place i j l n fail {
    case k {
      0u64     → Failed[{ status = 400u64, out = out }]
      k + 1u64 →
        case place {
          Bytes[b] →
            if i =? j {
              let r = receive_more (sized 18446744073709551615u64) out c "" fail;
              read_pieces k r.out c q max_body place 0u64 r.last l n fail
            } else {
              let there = j - i; let e = if b < there { i + b } else { j };
              let l : list⟨str⟩ = text out.buffer i e :: l; let b = b - (e - i);
              read_pieces k out c q max_body (if b =? 0u64 { Text[After] } else { Bytes[b] }) e j l n fail }
          Text[kind] →
            case line_end out.buffer i j {
              Bad     → Failed[{ status = 400u64, out = out }]
              Open    →
                if max_header + 1u64 < j - i { Failed[{ status = 400u64, out = out }] } else {
                  let old = text out.buffer i j; let r = receive_more (sized 18446744073709551615u64) out c old fail;
                  read_pieces k r.out c q max_body place 0u64 r.last l n fail }
              Line[e] →
                let next = e + 2u64;
                if max_header < e - i { Failed[{ status = 400u64, out = out }] } else {
                case after_line out.buffer i e kind (max_body - n) {
                  Stop[status] → Failed[{ status = status, out = out }]
                  Next[place]  →
                    let b : uint64 = case place { Bytes[b] → b | Text[_] → 0u64 };
                    read_pieces k out (allow c b) q max_body place next j l (n + b) fail
                  Finished     →
                    let rest = text out.buffer next j; let body = concat (rev l);
                    Whole[{ request = { (q : request) with body, size = n }, rest = rest, out = out }] } } } } } }

val whole_request : out → connection → request → uint64 → uint64 → uint64 → fails⟨task_error⟩ →ꜝ whole = fun out c q max_body stop last fail {
  if q.chunked {
    let out = if stop =? last { agree out c q fail } else { out };
    read_pieces (sized 18446744073709551615u64) out (hurry c) q max_body Text[Size] stop last [] 0u64 fail
  } else {
  if max_body < q.size { Failed[{ status = 413u64, out = out }] } else { sized_body out c q stop last fail } } }

// A client that sends or receives nothing for [patience] milliseconds is forgotten, and one that takes more time to send a
// whole header too. It has one millisecond more for each byte of a body, which has at most [max_body] bytes. A thread
// stops when no client comes for [idle] milliseconds: with [never], it does not stop.
type limits = { patience : uint64 ; max_body : uint64 ; idle : uint64 }

type service = { limits : limits ; handler : request ⇒ answer ; stop : stop }
// A client that never waits lets the others work after this number of requests.
val turn : uint64 = 64u64

// The requests of a client, until it closes the connection. The bytes of [old] are already received.
val rec serve_client : ∀o, sized64⟨o⟩ ⇒ out → connection → service → str → fails⟨task_error⟩ →ꜝ out =
  fun k out c v old fail {
    case k {
      0u64     → out
      k + 1u64 →
        let quick = hurry c;
        case read_header (sized (max_header + 1u64)) out quick old 0u64 fail {
          End[out]  → out
          Long[out] → send_page out c false false (error_page 431u64) fail
          Header[h] →
            let out = h.out;
            case parse out.buffer 0u64 h.stop {
              Refused[s] → send_page out c false false (error_page s) fail
              Request[q] →
                case whole_request out c q v.limits.max_body h.stop h.last fail {
                  Failed[e] → send_page e.out c false false (error_page e.status) fail
                  Whole[w]  →
                    let out = w.out; let keep : bool = w.request.keep && not out.closing; let q = { (w.request : request) with keep };
                    let out = respond out c q (v.handler q) fail;
                    if keep {
                      let out = if k.int % turn =? 0u64 { ready out c Send fail } else { out };
                      serve_client k out c v w.rest fail } else { out } } } } } }

val client_task : connection ⇒ service ⇒ (out →ꜝ ∀x:ο, x) = fun c v {
  fun out {
    let out = attempt out (fun out fail { serve_client (sized 18446744073709551615u64) out c v "" fail }) (fun e { e.out });
    end_sending c.socket; let out = close_connection out c; finish out } }

// The client number [who]. An error is its own one, or there are too many clients: the other ones go on.
val welcome : out → connection → socket → uint64 → service →ꜝ out = fun out l s who v {
  case catch_io (fun fail { some (new_connection l.poll s who fail) }) (fun e { close_socket s; None }) {
    None    → out
    Some[c] → let c = { (c : connection) with patience = v.limits.patience }; fork out (client_task c v) } }

// The clients that came before the end.
val rec last_clients : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → service →ꜝ out = fun k out l who v {
  case k {
    0u64     → out
    k + 1u64 →
      case catch_io (fun fail { accept l.socket fail }) (fun e { Later }) {
        Later   → out
        Done[s] → let out = welcome out l s who v; last_clients k out l (who + 1u64) v } } }

// Wait for the next client, or for the stop.
type next_client = [ Client of { socket : socket ; out : out } ; Stopped of out ]
type accepted = { client : tried⟨socket⟩ ; full : bool }
val rec wait_client : ∀o, sized64⟨o⟩ ⇒ out → connection → stop → fails⟨task_error⟩ →ꜝ next_client = fun k out l stop fail {
  let r = is_asked out stop; let out = r.out;
  if r.stop { Stopped[out] } else {
    let r : accepted = catch_io (fun fail { { client = accept l.socket fail, full = false } }) (fun e { { client = Later, full = is_full e } });
    case r.client {
      Done[s] → Client[{ socket = s, out = out }]
      Later   →
        let out = if r.full { pause out l 100u64 } else { ready out l Receive fail };
        case k { 0u64 → Stopped[out] | k + 1u64 → wait_client k out l stop fail } } } }

// Accept the clients, at most [k]. The number of the first one is [who]. At the end, or when the stop is asked, the
// connections that wait for a request are closed, and the other ones after their answer.
val rec serve_from : ∀o, sized64⟨o⟩ ⇒ out → connection → uint64 → service → fails⟨task_error⟩ →ꜝ out =
  fun k out l who v fail {
    case k {
      0u64     → close_all out
      k + 1u64 →
        case wait_client (sized 18446744073709551615u64) out l v.stop fail {
          Stopped[out] → let out = close_all out; let out = last_clients (sized 65536u64) out l who v; end_listening l.socket; out
          Client[r]    →
            let out = welcome r.out l r.socket who v;
            // the other threads can take the next client
            let out = ready out l Receive fail; serve_from k out l (who + 1u64) v fail } } }

// One thread: it has its own scheduler. The result is the error that stops it, if there is one.
val worker : socket ⇒ uint64 ⇒ service ⇒ꜝ option⟨io_error⟩ = fun s clients v {
  delim { catch_io (fun fail {
    let p = new_poll fail; let l = new_connection p s 0u64 fail; let l = { (l : connection) with patience = v.limits.idle }; watch_stop p v.stop 0u64 fail;
    run p (buffer_size - 1u64) (fun out {
      let out = attempt out (fun out fail { serve_from (sized clients) out l 1u64 v fail })
                  (fun e { if e.error.code =?ᵢ₃₂ late_error.code { close_all e.out } else { fail e.error } });
      finish out }) fail;
    close_poll p; None }) (fun e { some e }) } }
val rec workers : nat ⇒ socket ⇒ uint64 ⇒ service ⇒ꜝ option⟨io_error⟩ = fun n s clients v {
  case n {
    0    → None
    S[n] →
      let x = parallel { worker s clients v }; let y = workers n s clients v;
      case force x { None → y | Some[e] → some e } } }

// With [n + 1] threads: each of them accepts at most [clients] clients. The port 0 is chosen
// by the system: [started] receives the port, before the first client.
val serve : address ⇒ nat ⇒ uint64 ⇒ service ⇒ (uint16 →ꜝ {}) ⇒ fails⟨io_error⟩ →ꜝ {} =
  fun a n clients v started fail {
    let s = listen a fail; started (port_of s fail);
    let r = workers S[n] s clients v; close_socket s;
    case r { None → {} | Some[e] → fail e } }
