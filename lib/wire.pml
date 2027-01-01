// Messages in bytes with a server of windows, and the events of a window. All the numbers have their lowest byte first.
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
include lib.socket
include lib.poll
include lib.scheduler
include lib.tasks

//// Bytes ///////////////////////////////////////////////////////////////////

// The parts of a message: numbers of 1, 2 and 4 bytes, and strings.
type part = [ B of uint64 ; H of uint64 ; W of uint64 ; S of str ]
val byte : uint64 ⇒ uint64 ⇒ uint8 = fun n i { u8_of_u64 (u64_shr n (8u64 * i)) }
val bytes_of : part ⇒ str = fun p {
  case p { B[n] → array_init 0u64 0u64 (fun i { byte n i }) | H[n] → array_init 0u64 1u64 (fun i { byte n i })
         | W[n] → array_init 0u64 3u64 (fun i { byte n i }) | S[s] → s } }
val pack : list⟨part⟩ ⇒ str = fun l { concat (map bytes_of l) }
// What is missing to have a multiple of 4.
val padding : uint64 ⇒ str = fun n {
  let r = n % 4u64; if r =? 0u64 { "" } else { array_init 0u64 (3u64 - r) (fun i { 0u8 }) } }
val get8 : str ⇒ uint64 ⇒ uint64 = fun t i { u8_to_u64 (at t i) }
val get16 : str ⇒ uint64 ⇒ uint64 = fun t i { get8 t i + 256u64 * get8 t (i + 1u64) }
val get32 : str ⇒ uint64 ⇒ uint64 = fun t i { get16 t i + 65536u64 * get16 t (i + 2u64) }
val slice : str ⇒ uint64 ⇒ uint64 ⇒ str = fun t i n { if n =? 0u64 { "" } else { array_init 0u64 (n - 1u64) (fun j { at t (i + j) }) } }

//// Reading and writing /////////////////////////////////////////////////////

// [rest] is what was received and not read.
type input = { out : out ; rest : str }
type read = { bytes : str ; input : input }

val wrong : ∀a, out → fails⟨task_error⟩ →ꜝ a = fun out fail { fail { error = { code = 0i32 }, out = out } }
val rec read_more : ∀o, sized64⟨o⟩ ⇒ input → connection → uint64 → fails⟨task_error⟩ →ꜝ read = fun k i c n fail {
  let size = length i.rest;
  if n ≤ size { { bytes = slice i.rest 0u64 n, input = { out = i.out, rest = slice i.rest n (size - n) } } } else {
    case k {
      0u64     → wrong i.out fail
      k + 1u64 →
        let r = read_some i.out c 4096u64 fail;
        if r.count =? 0u64 { wrong r.out fail } else {
          read_more k { out = r.out, rest = concat (i.rest :: slice r.bytes 0u64 r.count :: []) } c n fail } } } }
val read_bytes : input → connection → uint64 → fails⟨task_error⟩ →ꜝ read = fun i c n fail { read_more (sized 18446744073709551615u64) i c n fail }
val send : input → connection → str → fails⟨task_error⟩ →ꜝ input = fun i c s fail {
  let n = length s; use leq_refl64 n; { out = send_all i.out c s n {} fail, rest = i.rest } }

//// Events //////////////////////////////////////////////////////////////////

// A pixel of the window. If the mouse is on the left of the window or above it, this is an opposite modulo 2^64.
type place = { x : uint64 ; y : uint64 }
// The buttons are 1 for the left one, 2 for the middle and 3 for the right.
type mouse = { place : place ; button : uint64 }
// [Key] has the number of the key for X11. The program must draw the window after [Draw] and [Size].
type event = [ Key of uint64 ; Move of place ; Press of mouse ; Release of mouse ; Draw
             ; Size of { width : uint64 ; height : uint64 } ; Close ; Other ]
// A number of [n] bits with a sign.
val signed : uint64 ⇒ uint64 ⇒ uint64 = fun n x { let half = u64_shl 1u64 (n - 1u64); if x < half { x } else { x - 2u64 * half } }
