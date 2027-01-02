// A window of Wayland, without any library: messages in bytes on a socket.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.uint8
include lib.int32
include lib.int64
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
include lib.pointer
include lib.pointer_file

// The number of bytes that are sent or received, or the opposite of the number of an error. [c_send_with_file] also sends a file with
// [m] bytes of [t]: the server reads the picture there. [c_keymap] puts in [t] the last file that was received, and [c_give] writes in it.
// [c_ask] sends a file where another program writes, and gives the socket where we read it.
#if windows
extern "winsock2.h" val c_send_with_file : ∀c∈socket, ∀s t∈str, ∀n m∈uint64, n ≤ length s ⇒ m ≤ length t ⇒ꜝ int64 = "-WSAEAFNOSUPPORT"
extern "winsock2.h" val c_keymap :
  ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ ; result : int64 } = "(t[0] = 0, -WSAEAFNOSUPPORT)"
extern "winsock2.h" val c_ask : ∀c∈socket, ∀s∈str, ∀n∈uint64, n ≤ length s ⇒ꜝ socket = "INVALID_SOCKET"
extern "winsock2.h" val c_give : ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ꜝ int32 = "-WSAEAFNOSUPPORT"
#else
extern "lib/wayland.h" val c_send_with_file :
  ∀c∈socket, ∀s t∈str, ∀n m∈uint64, n ≤ length s ⇒ m ≤ length t ⇒ꜝ int64 = "pml_wayland_send(c, s, t, n, m)"
extern "lib/wayland.h" val c_keymap :
  ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ ; result : int64 } = "pml_wayland_keymap(t, n)"
extern "lib/wayland.h" val c_ask : ∀c∈socket, ∀s∈str, ∀n∈uint64, n ≤ length s ⇒ꜝ socket = "pml_wayland_ask(c, s, n)"
extern "lib/wayland.h" val c_give : ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ꜝ int32 = "pml_wayland_give(t, n)"
#endif

// The size in the message is computed from its parts.
val message : uint64 ⇒ uint64 ⇒ list⟨part⟩ ⇒ str = fun object code l {
  let body = pack l; concat (pack (W[object] :: H[code] :: H[length body + 8u64] :: []) :: body :: []) }
// A string has its size before it, with a zero at the end.
val text : str ⇒ list⟨part⟩ = fun s { let n = length s + 1u64; W[n] :: S[s] :: B[0u64] :: S[padding n] :: [] }

val rec fill : ∀o, sized64⟨o⟩ ⇒ input → connection → uint64 → fails⟨task_error⟩ →ꜝ read = fun k i c n fail {
  let size = length i.rest;
  if n ≤ size { { bytes = slice i.rest 0u64 n, input = { out = i.out, rest = slice i.rest n (size - n) } } } else {
    case k {
      0u64     → wrong i.out fail
      k + 1u64 →
        let t = array_make 0u64 4095u64 0u8; let m = length t; use leq_refl64 m; let r = c_receive_with_file c.socket t m {}; let e = r.result;
        if e <ᵢ₆₄ 0i64 {
          if must_wait e { fill k { out = ready i.out c Receive fail, rest = i.rest } c n fail } else { fail { error = error_of e, out = i.out } }
        } else { if e =?ᵢ₆₄ 0i64 { wrong i.out fail } else {
          fill k { out = i.out, rest = concat (i.rest :: slice r.t 0u64 (i64_to_u64 e) :: []) } c n fail } } } } }
type received = { object : uint64 ; code : uint64 ; body : str ; input : input }
val receive_message : input → connection → fails⟨task_error⟩ →ꜝ received = fun i c fail {
  let many : pos64 = 18446744073709551615u64; let r = fill (sized many) i c 8u64 fail; let t = r.bytes; let object = get32 t 0u64; let code = get16 t 4u64; let size = get16 t 6u64;
  if size < 8u64 { wrong r.input.out fail } else {
    let r = fill (sized many) r.input c (size - 8u64) fail; { object = object, code = code, body = r.bytes, input = r.input } } }

// The numbers that we give to the objects. The server wants them in the order of their creation: the ones from 11 are for the
// mouse, the keyboard and the pictures.
type globals = { compositor : uint64 ; memory : uint64 ; shell : uint64 ; seat : uint64 ; clipboard : uint64 ; shapes : uint64 }
val rec read_globals : ∀o, sized64⟨o⟩ ⇒ input → connection → globals → fails⟨task_error⟩ →ꜝ { input : input ; globals : globals } =
  fun k i c g fail {
    let r = receive_message i c fail;
    case k {
      0u64     → wrong r.input.out fail
      k + 1u64 →
        if r.object =? 3u64 { { input = r.input, globals = g } } else {
          if r.object =? 1u64 && r.code =? 0u64 { wrong r.input.out fail } else {
            let n = get32 r.body 0u64; let size = get32 r.body 4u64; let name = slice r.body 8u64 (if size =? 0u64 { 0u64 } else { size - 1u64 });
            let g : globals =
              if r.object =? 2u64 && r.code =? 0u64 {
                if str_equal name "wl_compositor" { { g with compositor = n } } else { if str_equal name "wl_shm" { { g with memory = n } } else {
                if str_equal name "xdg_wm_base" { { g with shell = n } } else { if str_equal name "wl_seat" { { g with seat = n } } else {
                if str_equal name "wl_data_device_manager" { { g with clipboard = n } } else {
                if str_equal name "wp_cursor_shape_manager_v1" { { g with shapes = n } } else { g } } } } } }
              } else { g };
            read_globals k r.input c g fail } } } }

// The text that describes the keyboard, the keys that are held, the number of the keyboard in the text, and the accent that waits.
type wayland_keyboard = { text : str ; bits : uint64 ; group : uint64 ; dead : uint64 }
// The clipboard. [device] is the object that describes it, or 0, [serial] the number of the last key or click, which the server wants, and [source]
// our object if the text is [copied], or 0. [offer] is the last text that is offered, with the name of its format or "", and [chosen] the one of the
// clipboard.
type offer = { id : uint64 ; format : str }
type wayland_clipboard = { device : uint64 ; serial : uint64 ; source : uint64 ; copied : str ; offer : offer ; chosen : offer }
// The mouse: [serial] is the number of its last arrival in the window, and [pointer] its form. The server knows the forms if [shapes] is not 0: [device] is the
// object that chooses them. Otherwise the pictures of the files are put in [surface], and [made] are the ones that were read.
type wayland_pointers = { serial : uint64 ; pointer : pointer ; shapes : uint64 ; device : uint64 ; surface : uint64 ; theme : pointer_theme
                        ; made : list⟨{ pointer : pointer ; picture : option⟨pointer_picture⟩ }⟩ }
// [next] is the number of the next picture. [width] and [height] are the last size that the server asked, [place] is the one of the
// mouse, and [mouse] and [keys] are the numbers of the mouse and of the keyboard, or 0.
type wayland_window =
  { link : connection ; next : uint64 ; width : uint64 ; height : uint64 ; place : place ; mouse : uint64 ; keys : uint64
  ; pointers : wayland_pointers ; keyboard : wayland_keyboard ; clipboard : wayland_clipboard }
type wayland_opened = { input : input ; window : wayland_window }

// The name of the socket of the server, if there is one.
val wayland_name : {} ⇒ꜝ option⟨str⟩ = fun _ {
  case variable "WAYLAND_DISPLAY" {
    None    → none
    Some[n] →
      if at n 0u64 =?₈ '/' { some n } else {
        case variable "XDG_RUNTIME_DIR" { None → none | Some[d] → some (concat (d :: "/" :: n :: [])) } } } }

val wayland_open : out → poll ⇒ str ⇒ str ⇒ uint64 ⇒ uint64 ⇒ fails⟨task_error⟩ →ꜝ wayland_opened = fun out p name title w h fail {
  let r : option⟨connection⟩ = catch_io (fun fail { let s = connect_local name fail; some (new_connection p s 1u64 fail) }) (fun e { none });
  case r {
    None    → wrong out fail
    Some[c] →
      let i : input = { out = out, rest = "" };
      let i = send i c (concat (message 1u64 1u64 (W[2u64] :: []) :: message 1u64 0u64 (W[3u64] :: []) :: [])) fail;
      let r = read_globals (sized 1000u64) i c { compositor = 0u64, memory = 0u64, shell = 0u64, seat = 0u64, clipboard = 0u64, shapes = 0u64 } fail; let g = r.globals;
      if g.compositor =? 0u64 || g.memory =? 0u64 || g.shell =? 0u64 { wrong r.input.out fail } else {
        let bind = fun n name id { message 2u64 0u64 (W[n] :: text name @ (W[1u64] :: W[id] :: [])) };
        let seat : list⟨str⟩ = if g.seat =? 0u64 { [] } else { bind g.seat "wl_seat" 7u64 :: [] };
        let surface =
          bind g.compositor "wl_compositor" 4u64 :: bind g.memory "wl_shm" 5u64 :: bind g.shell "xdg_wm_base" 6u64 :: seat
          @ (message 4u64 0u64 (W[8u64] :: []) :: message 6u64 2u64 (W[9u64] :: W[8u64] :: []) :: message 9u64 1u64 (W[10u64] :: [])
             :: message 10u64 2u64 (text title) :: message 10u64 3u64 (text title) :: message 8u64 6u64 [] :: []);
        // 11 is the one that makes the objects of the clipboard, and 12 the one of our seat
        let has_clipboard = 0u64 < g.clipboard && 0u64 < g.seat;
        let clipboard : str = if has_clipboard { concat (bind g.clipboard "wl_data_device_manager" 11u64 :: message 11u64 1u64 (W[12u64] :: W[7u64] :: []) :: []) } else { "" };
        let next = if has_clipboard { 13u64 } else { 11u64 }; let has_shapes = 0u64 < g.shapes;
        let shapes : str = if has_shapes { bind g.shapes "wp_cursor_shape_manager_v1" next } else { "" };
        let pointers : wayland_pointers = { serial = 0u64, pointer = Arrow, shapes = if has_shapes { next } else { 0u64 }, device = 0u64, surface = 0u64
                                          , theme = chosen_theme default_theme, made = [] };
        let i = send r.input c (concat (surface @ (clipboard :: shapes :: []))) fail; let no_offer : offer = { id = 0u64, format = "" };
        { input = i, window = { link = c, next = if has_shapes { next + 1u64 } else { next }, width = w, height = h, place = { x = 0u64, y = 0u64 }, mouse = 0u64, keys = 0u64
                                , pointers = pointers, keyboard = { text = "", bits = 0u64, group = 0u64, dead = 0u64 }
                                , clipboard = { device = if has_clipboard { 12u64 } else { 0u64 }, serial = 0u64, source = 0u64, copied = "", offer = no_offer, chosen = no_offer } } } } } }

val rec send_with : ∀o, sized64⟨o⟩ ⇒ input → connection → str → str → fails⟨task_error⟩ →ꜝ input = fun k i c s t fail {
  let n = length s; let m = length t; use leq_refl64 n; use leq_refl64 m; let r = c_send_with_file c.socket s t n m {} {};
  if r <ᵢ₆₄ 0i64 {
    if must_wait r { case k { 0u64 → wrong i.out fail | k + 1u64 → send_with k { out = ready i.out c Send fail, rest = i.rest } c s t fail } }
    else { fail { error = error_of r, out = i.out } }
  } else { let d = i64_to_u64 r; if d =? n { i } else { send i c (slice s d (n - d)) fail } } }

// The picture is a file that the server reads. The server says when it does not need it any more.
val wayland_show : input → wayland_window → picture → fails⟨task_error⟩ →ꜝ wayland_opened = fun i x p fail {
  let size = length p.bytes; let pool = x.next; let buffer = pool + 1u64;
  let i = send_with (sized 1000u64) i x.link (message 5u64 0u64 (W[pool] :: W[size] :: [])) p.bytes fail;
  let i = send i x.link (concat (message pool 0u64 (W[buffer] :: W[0u64] :: W[p.width] :: W[p.height] :: W[4u64 * p.width] :: W[1u64] :: [])
    :: message pool 1u64 [] :: message 8u64 1u64 (W[buffer] :: W[0u64] :: W[0u64] :: [])
    :: message 8u64 2u64 (W[0u64] :: W[0u64] :: W[p.width] :: W[p.height] :: []) :: message 8u64 6u64 [] :: [])) fail;
  { input = i, window = { (x : wayland_window) with next = buffer + 1u64 } } }

//// The mouse ///////////////////////////////////////////////////////////////

val shape_of : pointer ⇒ uint64 = fun k { case k { Arrow → 1u64 | Hand → 4u64 | Beam → 9u64 | Grab → 16u64 | Sideways → 26u64 | Upright → 27u64 } }
type pointer_read = { found : option⟨pointer_picture⟩ ; pointers : wayland_pointers }
val rec made_before : list⟨{ pointer : pointer ; picture : option⟨pointer_picture⟩ }⟩ ⇒ pointer ⇒ option⟨option⟨pointer_picture⟩⟩ = fun l k {
  case l { [] → None | m :: l → if pointer_number m.pointer =? pointer_number k { Some[m.picture] } else { made_before l k } } }
val read_pointer : wayland_pointers ⇒ꜝ pointer_read = fun p {
  case made_before p.made p.pointer { Some[q] → { found = q, pointers = p } | None →
    let q = pointer_picture_for p.theme p.pointer; { found = q, pointers = { (p : wayland_pointers) with made = { pointer = p.pointer, picture = q } :: p.made } } } }
val with_pointers : wayland_window ⇒ wayland_pointers ⇒ uint64 ⇒ wayland_window = fun x p next { { (x : wayland_window) with pointers = p, next = next } }
// The server forgets the form when the mouse leaves the window.
val give_pointer : input → wayland_window → fails⟨task_error⟩ →ꜝ wayland_opened = fun i x fail {
  let p = x.pointers;
  if p.serial =? 0u64 || x.mouse =? 0u64 { { input = i, window = x } } else {
  if 0u64 < p.shapes {
    let is_new = p.device =? 0u64; let device = if is_new { x.next } else { p.device };
    let i = send i x.link (concat ((if is_new { message p.shapes 1u64 (W[device] :: W[x.mouse] :: []) } else { "" }) :: message device 1u64 (W[p.serial] :: W[shape_of p.pointer] :: []) :: [])) fail;
    { input = i, window = with_pointers x { (p : wayland_pointers) with device = device } (if is_new { device + 1u64 } else { x.next }) }
  } else {
    let r = read_pointer p; let p = r.pointers;
    case r.found { None → { input = i, window = with_pointers x p x.next } | Some[q] →
      let is_new = p.surface =? 0u64; let surface = if is_new { x.next } else { p.surface }; let pool = if is_new { surface + 1u64 } else { x.next }; let buffer = pool + 1u64;
      let i = if is_new { send i x.link (message 4u64 0u64 (W[surface] :: [])) fail } else { i };
      let i = send_with (sized 1000u64) i x.link (message 5u64 0u64 (W[pool] :: W[length q.bytes] :: [])) q.bytes fail;
      let i = send i x.link (concat (message pool 0u64 (W[buffer] :: W[0u64] :: W[q.width] :: W[q.height] :: W[4u64 * q.width] :: W[0u64] :: []) :: message pool 1u64 []
        :: message x.mouse 0u64 (W[p.serial] :: W[surface] :: W[q.x] :: W[q.y] :: []) :: message surface 1u64 (W[buffer] :: W[0u64] :: W[0u64] :: [])
        :: message surface 2u64 (W[0u64] :: W[0u64] :: W[q.width] :: W[q.height] :: []) :: message surface 6u64 [] :: [])) fail;
      { input = i, window = with_pointers x { (p : wayland_pointers) with surface = surface } (buffer + 1u64) } } } } }
val wayland_point : input → wayland_window → pointer → fails⟨task_error⟩ →ꜝ wayland_opened = fun i x k fail {
  give_pointer i (with_pointers x { (x.pointers : wayland_pointers) with pointer = k } x.next) fail }

type wayland_event = { event : event ; input : input ; window : wayland_window }

//// The clipboard ///////////////////////////////////////////////////////////

val with_clipboard : wayland_window ⇒ wayland_clipboard ⇒ wayland_window = fun x k { { (x : wayland_window) with clipboard = k } }
val utf8_format : str = "text/plain;charset=utf-8"
// Our text is the one of the clipboard, until another program has one.
val wayland_copy : input → wayland_window → str → fails⟨task_error⟩ →ꜝ wayland_opened = fun i x s fail {
  let k = x.clipboard; let id = x.next;
  if k.device =? 0u64 { { input = i, window = x } } else {
    let offers = fun name { message id 0u64 (text name) };
    let i = send i x.link (concat (message 11u64 0u64 (W[id] :: []) :: offers utf8_format :: offers "UTF8_STRING" :: offers "text/plain"
      :: message k.device 1u64 (W[id] :: W[k.serial] :: []) :: [])) fail;
    { input = i, window = with_clipboard { (x : wayland_window) with next = id + 1u64 }
        { device = k.device, serial = k.serial, source = id, copied = s, offer = k.offer, chosen = k.chosen } } } }
// All that comes until the other program has finished.
type text_read = { text : str ; out : out }
val rec read_all : ∀o, sized64⟨o⟩ ⇒ out → connection → list⟨str⟩ → fails⟨task_error⟩ →ꜝ text_read = fun n out c l fail {
  let r = read_some out c 65536u64 fail;
  if r.count =? 0u64 { { text = concat (rev l), out = r.out } } else {
    let l : list⟨str⟩ = slice r.bytes 0u64 r.count :: l; case n { 0u64 → { text = concat (rev l), out = r.out } | n + 1u64 → read_all n r.out c l fail } } }
// The result of [f], or the one of [g] for an error.
val or_text : out → (out → fails⟨task_error⟩ →ꜝ text_read) → (task_error →ꜝ text_read) →ꜝ text_read = fun out f g {
  save k { f out (fun e { restore k (g e) }) } }
// The text of the clipboard, or "". The other program has two seconds to give it: our window does nothing else.
val wayland_ask : input → wayland_window → fails⟨task_error⟩ →ꜝ wayland_event = fun i x fail {
  let k = x.clipboard; let went = fun i s { { event = Paste[s], input = i, window = x } };
  if 0u64 < k.source { went i k.copied } else {
  if k.chosen.id =? 0u64 || length k.chosen.format =? 0u64 { { event = Other, input = i, window = x } } else {
    let m = message k.chosen.id 1u64 (text k.chosen.format); let n = length m; use leq_refl64 n; let s = c_ask x.link.socket m n {};
    let r = or_text i.out (fun out fail {
      let stop : fails⟨io_error⟩ = fun e { fail { error = e, out = out } };
      let s = made s stop; let c = new_connection x.link.poll s 2u64 stop; let c : connection = hurry { (c : connection) with patience = 2000u64 };
      let r = or_text out (fun out fail { read_all (sized 1000000u64) out c [] fail }) (fun e { { text = "", out = e.out } });
      { text = r.text, out = close_connection r.out c } }) (fun e { { text = "", out = e.out } });
    went { out = r.out, rest = i.rest } r.text } } }
// What another program offers, and the one that is in the clipboard. [o] is the object and [code] the event.
val offer_event : input → wayland_window → uint64 → uint64 → str → fails⟨task_error⟩ →ꜝ wayland_event = fun i x o code t fail {
  let k = x.clipboard; let set = fun i offer chosen {
    { event = Other, input = i
    , window = with_clipboard x { device = k.device, serial = k.serial, source = k.source, copied = k.copied, offer = offer, chosen = chosen } } };
  if o =? k.device {
    let id = get32 t 0u64;
    if code =? 0u64 { set i { id = id, format = "" } k.chosen } else {
    if code =? 5u64 {
      let i = if 0u64 < k.chosen.id { send i x.link (message k.chosen.id 2u64 []) fail } else { i };
      set i k.offer (if id =? k.offer.id { k.offer } else { { id = id, format = "" } }) } else { { event = Other, input = i, window = x } } }
  } else {
    let size = get32 t 0u64; let name = slice t 4u64 (if size =? 0u64 { 0u64 } else { size - 1u64 });
    let good = o =? k.offer.id && code =? 0u64 && (str_equal name utf8_format || (length k.offer.format =? 0u64 && str_equal name "UTF8_STRING"));
    if good { set i { id = o, format = name } k.chosen } else { { event = Other, input = i, window = x } } } }
// Another program wants our text, or there is another text in the clipboard.
val source_event : input → wayland_window → uint64 → fails⟨task_error⟩ →ꜝ wayland_event = fun i x code fail {
  let k = x.clipboard;
  if code =? 1u64 { let s = k.copied; let n = length s; use leq_refl64 n; let _ = c_give s n {}; { event = Other, input = i, window = x } } else {
  if code =? 2u64 {
    { event = Other, input = send i x.link (message k.source 1u64 []) fail
    , window = with_clipboard x { device = k.device, serial = k.serial, source = 0u64, copied = "", offer = k.offer, chosen = k.chosen } }
  } else { { event = Other, input = i, window = x } } } }
// The server wants the number of the key or of the click that asks to copy.
val with_serial : wayland_window ⇒ str ⇒ wayland_window = fun x t {
  let k = x.clipboard; with_clipboard x { device = k.device, serial = get32 t 0u64, source = k.source, copied = k.copied, offer = k.offer, chosen = k.chosen } }
// The place of the mouse has 8 bits after the point.
val moved : input ⇒ wayland_window ⇒ str ⇒ uint64 ⇒ wayland_event = fun i x t k {
  let p : place = { x = signed 24u64 (get32 t k / 256u64), y = signed 24u64 (get32 t (k + 4u64) / 256u64) };
  let w : wayland_window = { (x : wayland_window) with place = p }; { event = Move[p], input = i, window = w } }
val mouse_event : input ⇒ wayland_window ⇒ uint64 ⇒ str ⇒ wayland_event = fun i x code t {
  if code =? 0u64 { moved i x t 8u64 } else {
  if code =? 2u64 { moved i x t 4u64 } else {
  // the wheel: the direction, and a number with 8 bits after the point
  if code =? 4u64 && get32 t 4u64 =? 0u64 {
    let b = if get32 t 8u64 < 2147483648u64 { 5u64 } else { 4u64 }; { event = Press[{ place = x.place, button = b }], input = i, window = x } } else {
  let b = get32 t 8u64;
  let n = if b =? 272u64 { 1u64 } else { if b =? 273u64 { 3u64 } else { if b =? 274u64 { 2u64 } else { 0u64 } } };
  let m : mouse = { place = x.place, button = n };
  if code =? 3u64 && 0u64 < n {
    let e : event = if get32 t 12u64 =? 1u64 { Press[m] } else { Release[m] }; { event = e, input = i, window = x } } else {
    { event = Other, input = i, window = x } } } } } }
// A size of 0 lets us choose.
val asked_size : wayland_window ⇒ str ⇒ wayland_window = fun x t {
  let w = get32 t 0u64; let h = get32 t 4u64;
  if 0u64 < w && 0u64 < h { { (x : wayland_window) with width = w, height = h } } else { x } }

// The server says which devices it has: 1 for the mouse and 2 for the keyboard.
val take_devices : input → wayland_window → uint64 → fails⟨task_error⟩ →ꜝ wayland_event = fun i x n fail {
  let ask = fun b id next { if u64_shr n b % 2u64 =? 1u64 && id =? 0u64 { message 7u64 b (W[next] :: []) } else { "" } };
  let a = ask 0u64 x.mouse x.next; let mouse = if length a =? 0u64 { x.mouse } else { x.next };
  let next = if length a =? 0u64 { x.next } else { x.next + 1u64 };
  let b = ask 1u64 x.keys next; let keys = if length b =? 0u64 { x.keys } else { next };
  let next = if length b =? 0u64 { next } else { next + 1u64 };
  { event = Other, input = send i x.link (concat (a :: b :: [])) fail
  , window = { (x : wayland_window) with next = next, mouse = mouse, keys = keys } } }
val with_keyboard : input ⇒ wayland_window ⇒ event ⇒ wayland_keyboard ⇒ wayland_event = fun i x e k {
  { event = e, input = i, window = { (x : wayland_window) with keyboard = k } } }
val read_keymap : uint64 ⇒ꜝ str = fun n {
  let t = array_make 0u64 (if n =? 0u64 { 0u64 } else { n - 1u64 }) 0u8; let m = length t; use leq_refl64 m; let r = c_keymap t m {}; r.t }
val keyboard_event : input ⇒ wayland_window ⇒ uint64 ⇒ str ⇒ꜝ wayland_event = fun i x code t {
  let k = x.keyboard;
  if code =? 0u64 { with_keyboard i x Other { text = read_keymap (min64 (get32 t 4u64) 1048576u64), bits = 0u64, group = 0u64, dead = 0u64 } } else {
  if code =? 3u64 && get32 t 12u64 =? 1u64 {
    let p = press_key (symbols_of k.text (get32 t 8u64 + 8u64) k.group) (modifiers_of k.bits) k.dead;
    with_keyboard i x p.event { text = k.text, bits = k.bits, group = k.group, dead = p.dead } } else {
  if code =? 4u64 {
    let bits = u64_or (u64_or (get32 t 4u64) (get32 t 8u64)) (get32 t 12u64);
    with_keyboard i x Other { text = k.text, bits = bits, group = get32 t 16u64, dead = k.dead } } else { { event = Other, input = i, window = x } } } } }

val wayland_next : input → wayland_window → fails⟨task_error⟩ →ꜝ wayland_event = fun i x fail {
  let r = receive_message i x.link fail; let t = r.body; let i = r.input; let o = r.object; let code = r.code;
  let reply = fun i m fail { { event = Other, input = send i x.link m fail, window = x } };
  if o =? 1u64 && code =? 0u64 { wrong i.out fail } else {
  if o =? 6u64 { reply i (message 6u64 3u64 (W[get32 t 0u64] :: [])) fail } else {
  if 0u64 < o && o =? x.mouse && code =? 0u64 {
    let r = give_pointer i (with_pointers x { (x.pointers : wayland_pointers) with serial = get32 t 0u64 } x.next) fail; mouse_event r.input r.window code t } else {
  if 0u64 < o && o =? x.mouse { mouse_event i (if code =? 3u64 { with_serial x t } else { x }) code t } else {
  if 0u64 < o && o =? x.keys { keyboard_event i (if code =? 3u64 { with_serial x t } else { x }) code t } else {
  if o =? 7u64 && code =? 0u64 { take_devices i x (get32 t 0u64) fail } else {
  if o =? 9u64 {
    let i = send i x.link (message 9u64 4u64 (W[get32 t 0u64] :: [])) fail;
    { event = Size[{ width = x.width, height = x.height }], input = i, window = x } } else {
  if o =? 10u64 && code =? 1u64 { { event = Close, input = i, window = x } } else {
  if o =? 10u64 && code =? 0u64 { { event = Other, input = i, window = asked_size x t } } else {
  if 0u64 < o && (o =? x.clipboard.device || 4278190080u64 ≤ o) { offer_event i x o code t fail } else {
  if 0u64 < o && o =? x.clipboard.source { source_event i x code fail } else {
  // the server has finished with this picture
  if 10u64 < o && code =? 0u64 && not (o =? x.pointers.surface) { reply i (message o 0u64 []) fail } else { { event = Other, input = i, window = x } } } } } } } } } } } } } }
