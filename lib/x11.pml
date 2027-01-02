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
include lib.text
include lib.pointer
include lib.pointer_file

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
// The clipboard: the names of X11 for what we use, the text that we have given, and the pieces of a large text that comes, the last one first.
// [place] is the property of our window where the other programs write.
type x11_clipboard = { clipboard : uint64 ; utf8 : uint64 ; targets : uint64 ; large : uint64 ; place : uint64 ; copied : str ; is_large : bool ; pieces : list⟨str⟩ }
// The pictures of the mouse: [render] is the number of the extension that makes them, or 0, [format] the one of our pictures, and [made] what was already made.
type x11_pointers = { theme : pointer_theme ; render : uint64 ; format : uint64 ; made : list⟨{ pointer : pointer ; id : uint64 }⟩ }
// [next] is a number for the next object, and [visual] the kind of the colors.
type x11_window = { next : uint64 ; visual : uint64 ; pointers : x11_pointers ; link : connection ; id : uint64 ; gc : uint64 ; close : uint64 ; longest : uint64 ; depth : uint64 ; symbols : symbols ; dead : uint64 ; clipboard : x11_clipboard }
type x11_opened = { input : input ; window : x11_window }
// The events that come before the answer of a request are forgotten: there is no window yet.
val rec answer : ∀o, sized64⟨o⟩ ⇒ input → connection → fails⟨task_error⟩ →ꜝ read = fun k i c fail {
  let r = read_bytes i c 32u64 fail; let kind = get8 r.bytes 0u64;
  if kind =? 1u64 { r } else {
    case k { 0u64 → wrong r.input.out fail | k + 1u64 → if kind =? 0u64 { wrong r.input.out fail } else { answer k r.input c fail } } } }
val atom : input → connection → str → fails⟨task_error⟩ →ꜝ read = fun i c name fail {
  let i = send i c (request 16u64 0u64 (H[length name] :: H[0u64] :: S[name] :: [])) fail; answer (sized 1000u64) i c fail }

// An answer with what follows it.
val long_answer : input → connection → str → fails⟨task_error⟩ →ꜝ read = fun i c s fail {
  let i = send i c s fail; let r = answer (sized 1000u64) i c fail; read_bytes r.input c (4u64 * get32 r.bytes 4u64) fail }

// What the user has chosen for the mouse is in a text of the first window, with a line for each name.
val resource : str ⇒ str ⇒ str = fun t name {
  let n = length t; let i = find t 0u64 name; if n ≤ i { "" } else {
    let is_space = fun c { c =?₈ ' ' || c =?₈ '\t' || c =?₈ ':' }; let i = skip is_space t (i + length name);
    part_of t i (skip (fun c { not (c =?₈ '\n') }) t i) } }
// The format with 32 bits for each point, among the [n] ones from [i].
val rec #loop find_format : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 = fun n t i {
  case n { 0u64 → 0u64 | n + 1u64 →
    let good = get8 t (i + 4u64) =? 1u64 && get8 t (i + 5u64) =? 32u64 && get16 t (i + 8u64) =? 16u64 && get16 t (i + 12u64) =? 8u64
      && get16 t (i + 16u64) =? 0u64 && get16 t (i + 20u64) =? 24u64 && get16 t (i + 22u64) =? 255u64;
    if good { get32 t i } else { find_format n t (i + 28u64) } } }
val find_pointers : input → connection → uint64 → fails⟨task_error⟩ →ꜝ { input : input ; pointers : x11_pointers } = fun i c root fail {
  let r = long_answer i c (request 20u64 0u64 (W[root] :: W[23u64] :: W[31u64] :: W[0u64] :: W[16384u64] :: [])) fail; let t = r.bytes;
  let name = resource t "Xcursor.theme"; let size = read_number 10u64 (resource t "Xcursor.size") 0u64;
  let theme = chosen_theme { name = if length name =? 0u64 { default_theme.name } else { name }, size = if size =? 0u64 { default_theme.size } else { size } };
  let i = send r.input c (request 98u64 0u64 (H[6u64] :: H[0u64] :: S["RENDER"] :: S[padding 6u64] :: [])) fail;
  let r = answer (sized 1000u64) i c fail; let render = if get8 r.bytes 8u64 =? 0u64 { 0u64 } else { get8 r.bytes 9u64 };
  if render =? 0u64 { { input = r.input, pointers = { theme = theme, render = 0u64, format = 0u64, made = [] } } } else {
    let i = send r.input c (request render 0u64 (W[0u64] :: W[11u64] :: [])) fail; let r = answer (sized 1000u64) i c fail;
    let i = send r.input c (request render 1u64 []) fail; let r = answer (sized 1000u64) i c fail; let n = get32 r.bytes 8u64;
    let r = read_bytes r.input c (4u64 * get32 r.bytes 4u64) fail; let format = find_format (sized n) r.bytes 0u64;
    { input = r.input, pointers = { theme = theme, render = if format =? 0u64 { 0u64 } else { render }, format = format, made = [] } } } }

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
        let r = atom r.input c "CLIPBOARD" fail; let clipboard = get32 r.bytes 8u64; let r = atom r.input c "UTF8_STRING" fail; let utf8 = get32 r.bytes 8u64;
        let r = atom r.input c "TARGETS" fail; let targets = get32 r.bytes 8u64; let r = atom r.input c "INCR" fail; let large = get32 r.bytes 8u64;
        let r = atom r.input c "PML_PASTE" fail; let place = get32 r.bytes 8u64;
        let clipboard : x11_clipboard =
          { clipboard = clipboard, utf8 = utf8, targets = targets, large = large, place = place, copied = "", is_large = false, pieces = [] };
        let key = get8 t 26u64; let i = send r.input c (request 101u64 0u64 (B[key] :: B[get8 t 27u64 - key + 1u64] :: H[0u64] :: [])) fail;
        let r = answer (sized 1000u64) i c fail; let each = get8 r.bytes 1u64;
        let r = read_bytes r.input c (4u64 * get32 r.bytes 4u64) fail; let symbols = { first = key, each = each, table = r.bytes };
        let r = find_pointers r.input c root fail; let pointers = r.pointers;
        // events: keys, mouse, exposure, and changes of the window and of its properties
        let create = request 1u64 depth (W[id] :: W[root] :: H[0u64] :: H[0u64] :: H[w] :: H[h] :: H[0u64] :: H[1u64] :: W[visual]
                                         :: W[2048u64] :: W[4358221u64] :: []);
        let named = request 18u64 0u64 (W[id] :: W[39u64] :: W[31u64] :: B[8u64] :: B[0u64] :: H[0u64] :: W[length title] :: S[title] :: []);
        let asked = request 18u64 0u64 (W[id] :: W[protocols] :: W[4u64] :: B[32u64] :: B[0u64] :: H[0u64] :: W[1u64] :: W[close] :: []);
        let pen = request 55u64 0u64 (W[gc] :: W[id] :: W[0u64] :: []); let map = request 8u64 0u64 (W[id] :: []);
        let i = send r.input c (concat (create :: named :: asked :: pen :: map :: [])) fail;
        { input = i, window = { next = first + 2u64, visual = visual, pointers = pointers, link = c, id = id, gc = gc, close = close, longest = longest, depth = depth, symbols = symbols, dead = 0u64, clipboard = clipboard } }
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

//// The mouse ///////////////////////////////////////////////////////////////

// The pictures of the server, if there is no other one: the number of each one in the font "cursor".
val glyph_of : pointer ⇒ uint64 = fun k { case k { Arrow → 68u64 | Hand → 60u64 | Beam → 152u64 | Grab → 52u64 | Sideways → 108u64 | Upright → 116u64 } }
val rec made_pointer : list⟨{ pointer : pointer ; id : uint64 }⟩ ⇒ pointer ⇒ uint64 = fun l k {
  case l { [] → 0u64 | m :: l → if pointer_number m.pointer =? pointer_number k { m.id } else { made_pointer l k } } }
// The messages that make the object [id] for the mouse. The numbers after it are for what is only used here.
val make_pointer : x11_window ⇒ pointer ⇒ uint64 ⇒ꜝ str = fun x k id {
  let p = x.pointers; let a = id + 1u64; let b = id + 2u64; let c = id + 3u64;
  let usual = fun _ {
    let n = glyph_of k; let white = 65535u64;
    concat (request 45u64 0u64 (W[a] :: H[6u64] :: H[0u64] :: S["cursor"] :: S[padding 6u64] :: [])
      :: request 94u64 0u64 (W[id] :: W[a] :: W[a] :: H[n] :: H[n + 1u64] :: H[0u64] :: H[0u64] :: H[0u64] :: H[white] :: H[white] :: H[white] :: [])
      :: request 46u64 0u64 (W[a] :: []) :: []) };
  if p.render =? 0u64 { usual {} } else {
    case pointer_picture_for p.theme k { None → usual {} | Some[q] →
      concat (request 53u64 32u64 (W[a] :: W[x.id] :: H[q.width] :: H[q.height] :: []) :: request 55u64 0u64 (W[b] :: W[a] :: W[0u64] :: [])
        :: request 72u64 2u64 (W[a] :: W[b] :: H[q.width] :: H[q.height] :: H[0u64] :: H[0u64] :: B[0u64] :: B[32u64] :: H[0u64] :: S[q.bytes] :: [])
        :: request p.render 4u64 (W[c] :: W[a] :: W[p.format] :: W[0u64] :: []) :: request p.render 27u64 (W[id] :: W[c] :: H[q.x] :: H[q.y] :: [])
        :: request p.render 7u64 (W[c] :: []) :: request 60u64 0u64 (W[b] :: []) :: request 54u64 0u64 (W[a] :: []) :: []) } } }
val x11_point : input → x11_window → pointer → fails⟨task_error⟩ →ꜝ x11_opened = fun i x k fail {
  let old = made_pointer x.pointers.made k; let id = if old =? 0u64 { x.next } else { old };
  let make = if old =? 0u64 { make_pointer x k id } else { "" };
  let i = send i x.link (concat (make :: request 2u64 0u64 (W[x.id] :: W[16384u64] :: W[id] :: []) :: [])) fail;
  if old =? 0u64 {
    let p : x11_pointers = { (x.pointers : x11_pointers) with made = { pointer = k, id = id } :: x.pointers.made };
    { input = i, window = { (x : x11_window) with next = id + 4u64, pointers = p } } } else { { input = i, window = x } } }

//// The clipboard ///////////////////////////////////////////////////////////

// Our text is the one of the clipboard, until another program has one.
val x11_copy : input → x11_window → str → fails⟨task_error⟩ →ꜝ x11_opened = fun i x s fail {
  let i = send i x.link (request 22u64 0u64 (W[x.id] :: W[x.clipboard.clipboard] :: W[0u64] :: [])) fail;
  let k : x11_clipboard = { (x.clipboard : x11_clipboard) with copied = s }; { input = i, window = { (x : x11_window) with clipboard = k } } }
// Ask the text of the clipboard: it comes later, in an event.
val x11_ask : input → x11_window → fails⟨task_error⟩ →ꜝ input = fun i x fail {
  let k = x.clipboard; send i x.link (request 24u64 0u64 (W[x.id] :: W[k.clipboard] :: W[k.utf8] :: W[k.place] :: W[0u64] :: [])) fail }
// Write a text in the property [place] of the window [other], in several messages: the size of one is limited.
val rec put_text : ∀o, sized64⟨o⟩ ⇒ input → x11_window → uint64 → uint64 → str → uint64 → fails⟨task_error⟩ →ꜝ input = fun n i x other place s p fail {
  let size = min64 16000u64 (length s - p); let part = slice s p size;
  let i = send i x.link (request 18u64 (if p =? 0u64 { 0u64 } else { 2u64 })
    (W[other] :: W[place] :: W[x.clipboard.utf8] :: B[8u64] :: B[0u64] :: H[0u64] :: W[size] :: S[part] :: [])) fail;
  if length s ≤ p + size { i } else { case n { 0u64 → i | n + 1u64 → put_text n i x other place s (p + size) fail } } }
// Another program asks our text, or the kinds of text that we have. [t] is its message.
val give_text : input → x11_window → str → fails⟨task_error⟩ →ꜝ input = fun i x t fail {
  let k = x.clipboard; let other = get32 t 12u64; let target = get32 t 20u64; let place = get32 t 24u64; let s = k.copied;
  let i =
    if target =? k.utf8 { put_text (sized (length s)) i x other place s 0u64 fail } else {
    if target =? k.targets {
      send i x.link (request 18u64 0u64 (W[other] :: W[place] :: W[4u64] :: B[32u64] :: B[0u64] :: H[0u64] :: W[2u64] :: W[k.targets] :: W[k.utf8] :: [])) fail
    } else { i } };
  let given = if target =? k.utf8 || target =? k.targets { place } else { 0u64 };
  let done = B[31u64] :: B[0u64] :: H[0u64] :: W[get32 t 4u64] :: W[other] :: W[get32 t 16u64] :: W[target] :: W[given] :: W[0u64] :: W[0u64] :: [];
  send i x.link (request 25u64 0u64 (W[other] :: W[0u64] :: S[pack done] :: [])) fail }
val read_place : input → x11_window → fails⟨task_error⟩ →ꜝ input = fun i x fail {
  send i x.link (request 20u64 1u64 (W[x.id] :: W[x.clipboard.place] :: W[0u64] :: W[0u64] :: W[67108864u64] :: [])) fail }

type x11_next_event = { event : event ; input : input ; window : x11_window }
// The only answer that is awaited after the opening is the text of [place]. A large one comes in pieces, and the last one is empty.
val take_text : input → x11_window → str → fails⟨task_error⟩ →ꜝ x11_next_event = fun i x t fail {
  let r = read_bytes i x.link (4u64 * get32 t 4u64) fail; let s = slice r.bytes 0u64 (min64 (get32 t 16u64) (length r.bytes)); let k = x.clipboard;
  let set = fun is_large pieces { let k : x11_clipboard = { (k : x11_clipboard) with is_large = is_large, pieces = pieces }; { (x : x11_window) with clipboard = k } };
  if get32 t 8u64 =? k.large { { event = Other, input = r.input, window = set true [] } } else {
  if k.is_large {
    if length s =? 0u64 { { event = Paste[concat (rev k.pieces)], input = r.input, window = set false [] } }
    else { { event = Other, input = r.input, window = set true (s :: k.pieces) } } } else {
  { event = Paste[s], input = r.input, window = x } } } }
// The symbols of a key: two for each of two keyboards, then the two other ones of each.
val symbols_of_key : symbols ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun s n group k {
  let i = k % 2u64 + 2u64 * group + (if 2u64 ≤ k { 4u64 } else { 0u64 });
  if i < s.each { get32 s.table (4u64 * ((n - s.first) * s.each + i)) } else { 0u64 } }
val other_event : input → x11_window → str ⇒ x11_next_event = fun i x t { let kind = get8 t 0u64 % 128u64; let n = get8 t 1u64;
  let place : place = { x = signed 16u64 (get16 t 24u64), y = signed 16u64 (get16 t 26u64) };
  let state = get16 t 28u64; let group = if u64_shr state 13u64 % 4u64 =? 1u64 { 1u64 } else { 0u64 };
  let p : pressed =
    if kind =? 2u64 { press_key (symbols_of_key x.symbols n group) (modifiers_of state) x.dead } else { { event = Other, dead = x.dead } };
  let event : event =
    if kind =? 2u64 { p.event } else { if kind =? 6u64 { Move[place] } else {
    if kind =? 4u64 && n ≤ 5u64 { Press[{ place = place, button = n }] } else {
    if kind =? 5u64 && n ≤ 3u64 { Release[{ place = place, button = n }] } else { if kind =? 12u64 { Draw } else {
    if kind =? 22u64 { Size[{ width = get16 t 20u64, height = get16 t 22u64 }] } else {
    if kind =? 33u64 && get32 t 12u64 =? x.close { Close } else { Other } } } } } } };
  let x : x11_window = { (x : x11_window) with dead = p.dead };
  { event = event, input = i, window = x } }
val x11_next : input → x11_window → fails⟨task_error⟩ →ꜝ x11_next_event = fun i x fail {
  let r = read_bytes i x.link 32u64 fail; let t = r.bytes; let kind = get8 t 0u64 % 128u64; let k = x.clipboard; let i = r.input;
  let went = fun i { { event = Other, input = i, window = x } };
  if kind =? 1u64 { take_text i x t fail } else {
  if kind =? 30u64 { went (give_text i x t fail) } else {
  if kind =? 31u64 && 0u64 < get32 t 20u64 { went (read_place i x fail) } else {
  // another piece of a large text
  if kind =? 28u64 && k.is_large && get32 t 8u64 =? k.place && get8 t 16u64 =? 0u64 { went (read_place i x fail) } else { other_event i x t } } } } }
