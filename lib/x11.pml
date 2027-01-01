// A window of X11, without any library: messages in bytes on a socket. All the numbers have their lowest byte first.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.uint8
include lib.int32
include lib.array
include lib.string
include lib.chars
include lib.error
include lib.file
include lib.environment
include lib.socket
include lib.poll
include lib.scheduler
include lib.tasks
include lib.event
include lib.wire
include lib.keyboard
include lib.picture

// The size in the message is computed from its parts.
val request : uint64 ⇒ uint64 ⇒ list⟨part⟩ ⇒ str = fun code detail l {
  let body = pack l; let n = length body; concat (pack (B[code] :: B[detail] :: H[(n + 7u64) / 4u64] :: []) :: body :: padding n :: []) }

//// The key of the user /////////////////////////////////////////////////////

// The file has for each display: a family, an address, a number, the name of the method and the key. Each string has its size
// before it, with the highest byte first.
val size_at : str ⇒ uint64 ⇒ uint64 = fun t i { 256u64 * get8 t i + get8 t (i + 1u64) }
val rec find_key : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ str ⇒ str = fun k t i number {
  case k {
    0u64     → ""
    k + 1u64 →
      if length t ≤ i { "" } else {
        let a = i + 2u64; let n = a + 2u64 + size_at t a; let m = n + 2u64 + size_at t n; let d = m + 2u64 + size_at t m;
        let good : bool = str_equal (slice t (m + 2u64) (size_at t m)) "MIT-MAGIC-COOKIE-1"
          && (size_at t n =? 0u64 || str_equal (slice t (n + 2u64) (size_at t n)) number);
        if good { slice t (d + 2u64) (size_at t d) } else { find_key k t (d + 2u64 + size_at t d) number } } } }
val key_of : str ⇒ꜝ str = fun number {
  let file : str = case variable "XAUTHORITY" { Some[f] → f | None → case variable "HOME" { Some[h] → concat (h :: "/.Xauthority" :: []) | None → "" } };
  delim { catch_io (fun fail { let t = read_file file fail; find_key (sized (length t)) t 0u64 number }) (fun e { "" }) } }

//// The window //////////////////////////////////////////////////////////////

// The symbols of all the keys from the number [first], [each] numbers of 4 bytes for each key.
type symbols = { first : uint64 ; each : uint64 ; table : str }
type x11_window = { link : connection ; id : uint64 ; gc : uint64 ; close : uint64 ; longest : uint64 ; depth : uint64 ; symbols : symbols ; dead : uint64 }
type x11_opened = { input : input ; window : x11_window }
// The events that come before the answer of a request are forgotten: there is no window yet.
val rec answer : ∀o, sized64⟨o⟩ ⇒ input → connection → fails⟨task_error⟩ →ꜝ read = fun k i c fail {
  let r = read_bytes i c 32u64 fail; let kind = get8 r.bytes 0u64;
  if kind =? 1u64 { r } else {
    case k { 0u64 → wrong r.input.out fail | k + 1u64 → if kind =? 0u64 { wrong r.input.out fail } else { answer k r.input c fail } } } }
val atom : input → connection → str → fails⟨task_error⟩ →ꜝ read = fun i c name fail {
  let i = send i c (request 16u64 0u64 (H[length name] :: H[0u64] :: S[name] :: [])) fail; answer (sized 1000u64) i c fail }

// Connect to the display ":[number]", and open a window.
val x11_open : out → poll ⇒ str ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fails⟨task_error⟩ →ꜝ x11_opened = fun out p number title w h fail {
  let key = key_of number; let kind : str = if length key =? 0u64 { "" } else { "MIT-MAGIC-COOKIE-1" };
  let r : option⟨connection⟩ = catch_io (fun fail {
    let s = connect_local (concat ("/tmp/.X11-unix/X" :: number :: [])) fail; some (new_connection p s 1u64 fail) }) (fun e { none });
  case r {
    None    → wrong out fail
    Some[c] →
      let i : input = { out = out, rest = "" };
      let n = length kind; let m = length key;
      let hello = pack (B[108u64] :: B[0u64] :: H[11u64] :: H[0u64] :: H[n] :: H[m] :: H[0u64] :: S[kind] :: S[padding n] :: S[key] :: S[padding m] :: []);
      let i = send i c hello fail;
      let r = read_bytes i c 8u64 fail; let good = get8 r.bytes 0u64 =? 1u64;
      let r = read_bytes r.input c (4u64 * get16 r.bytes 6u64) fail; let t = r.bytes;
      if good {
        let first = get32 t 4u64; let longest = get16 t 18u64;
        // the first screen comes after the name of the server and the formats
        let name = get16 t 16u64; let screen = 32u64 + name + length (padding name) + 8u64 * get8 t 21u64;
        let root = get32 t screen; let visual = get32 t (screen + 32u64); let depth = get8 t (screen + 38u64);
        let id = first; let gc = first + 1u64;
        let r = atom r.input c "WM_PROTOCOLS" fail; let protocols = get32 r.bytes 8u64;
        let r = atom r.input c "WM_DELETE_WINDOW" fail; let close = get32 r.bytes 8u64;
        let key = get8 t 26u64; let i = send r.input c (request 101u64 0u64 (B[key] :: B[get8 t 27u64 - key + 1u64] :: H[0u64] :: [])) fail;
        let r = answer (sized 1000u64) i c fail; let each = get8 r.bytes 1u64;
        let r = read_bytes r.input c (4u64 * get32 r.bytes 4u64) fail; let symbols = { first = key, each = each, table = r.bytes };
        // events: keys, mouse, exposure, and changes of the window
        let create = request 1u64 depth (W[id] :: W[root] :: H[0u64] :: H[0u64] :: H[w] :: H[h] :: H[0u64] :: H[1u64] :: W[visual]
                                         :: W[2048u64] :: W[163917u64] :: []);
        let named = request 18u64 0u64 (W[id] :: W[39u64] :: W[31u64] :: B[8u64] :: B[0u64] :: H[0u64] :: W[length title] :: S[title] :: []);
        let asked = request 18u64 0u64 (W[id] :: W[protocols] :: W[4u64] :: B[32u64] :: B[0u64] :: H[0u64] :: W[1u64] :: W[close] :: []);
        let pen = request 55u64 0u64 (W[gc] :: W[id] :: W[0u64] :: []); let map = request 8u64 0u64 (W[id] :: []);
        let i = send r.input c (concat (create :: named :: asked :: pen :: map :: [])) fail;
        { input = i, window = { link = c, id = id, gc = gc, close = close, longest = longest, depth = depth, symbols = symbols, dead = 0u64 } }
      } else { wrong r.input.out fail } } }

// Send the lines from [y], as many as possible in each message. A pixel has 4 bytes: blue, green, red and nothing.
val rec show_from : ∀o, sized64⟨o⟩ ⇒ input → x11_window → picture → uint64 → fails⟨task_error⟩ →ꜝ input = fun k i x p y fail {
  if p.height ≤ y { i } else {
    case k {
      0u64     → i
      k + 1u64 →
        let line = 4u64 * p.width; let room = 4u64 * x.longest - 24u64; let most = if 0u64 < line { room / line } else { 0u64 };
        let left = p.height - y; let n = if left ≤ most { left } else { most };
        if n =? 0u64 { wrong i.out fail } else {
          let data = slice p.bytes (line * y) (line * n);
          let i = send i x.link (request 72u64 2u64 (W[x.id] :: W[x.gc] :: H[p.width] :: H[n] :: H[0u64] :: H[y] :: B[0u64] :: B[x.depth] :: H[0u64] :: S[data] :: [])) fail;
          show_from k i x p (y + n) fail } } } }
val x11_show : input → x11_window → picture → fails⟨task_error⟩ →ꜝ input = fun i x p fail { show_from (sized p.height) i x p 0u64 fail }

type x11_next_event = { event : event ; input : input ; window : x11_window }
// The symbols of a key: two for each of two keyboards, then the two other ones of each.
val symbols_of_key : symbols ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun s n group k {
  let i = k % 2u64 + 2u64 * group + (if 2u64 ≤ k { 4u64 } else { 0u64 });
  if i < s.each { get32 s.table (4u64 * ((n - s.first) * s.each + i)) } else { 0u64 } }
val x11_next : input → x11_window → fails⟨task_error⟩ →ꜝ x11_next_event = fun i x fail {
  let r = read_bytes i x.link 32u64 fail; let t = r.bytes; let kind = get8 t 0u64 % 128u64; let n = get8 t 1u64;
  let place : place = { x = signed 16u64 (get16 t 24u64), y = signed 16u64 (get16 t 26u64) };
  let state = get16 t 28u64; let group = if u64_shr state 13u64 % 4u64 =? 1u64 { 1u64 } else { 0u64 };
  let p : pressed =
    if kind =? 2u64 { press_key (symbols_of_key x.symbols n group) (modifiers_of state) x.dead } else { { event = Other, dead = x.dead } };
  let event : event =
    if kind =? 2u64 { p.event } else { if kind =? 6u64 { Move[place] } else {
    if kind =? 4u64 && n ≤ 3u64 { Press[{ place = place, button = n }] } else {
    if kind =? 5u64 && n ≤ 3u64 { Release[{ place = place, button = n }] } else { if kind =? 12u64 { Draw } else {
    if kind =? 22u64 { Size[{ width = get16 t 20u64, height = get16 t 22u64 }] } else {
    if kind =? 33u64 && get32 t 12u64 =? x.close { Close } else { Other } } } } } } };
  let x : x11_window = { (x : x11_window) with dead = p.dead };
  { event = event, input = r.input, window = x } }
