// Files, for all the systems. A function that may fail has an argument [fail], as in lib/error.pml, which
// receives the number of the error.
include lib.bool
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.int32
include lib.int64
include lib.uint8
include lib.array
include lib.index
include lib.array_ops
include lib.string
include lib.error
include lib.option

//// Strings for C ///////////////////////////////////////////////////////////

// C finds the end of a string with a zero.
val ends : str ⇒ bool = fun s {
  if array_min s ≤ array_max s { use inside_law s (array_max s); use leq_refl64 (array_max s); array_get s (array_max s) =?₈ 0u8 }
  else { false } }
type c_string = ∃s, s∈(str | ends s)

// The empty string if there is a zero in [s]: it is the name of no file.
val to_c : str ⇒ c_string = fun s {
  let n = length s; let p = array_min s;
  let or_zero : bool ⇒ char ⇒ bool = fun b c { if c =?₈ 0u8 { true } else { b } };
  let zero = array_fold index_u64 or_zero false s;
  let r = array_init 0u64 n (fun i { let j = p + i; if inside s j { if i <  n { array_get s j } else { 0u8 } } else { 0u8 } });
  if zero { [| 0u8 |] } else { if ends r { r } else { [| 0u8 |] } } }

//// Functions of C //////////////////////////////////////////////////////////

type same_length⟨t:τ⟩ = ∃b, b∈(str | length b ≡ length t)
// Are there [n] bytes from the position [p] ?
val room : str ⇒ uint64 ⇒ uint64 ⇒ bool = fun t p n { let l = length t; p ≤ l && n ≤ l - p }
// Number of bytes, or a negative number for an error.
type count⟨n⟩ = ∃r, r∈(int64 | r <ᵢ₆₄ 0i64 || i64_to_u64 r ≤ n)

extern "errno.h" val errno : {} ⇒ꜝ int32 = "errno"

#if windows
extern "io.h" type fd = int
extern "io.h" val number : ∀f∈fd, int32 = "f"
extern "io.h" val c_close : fd ⇒ꜝ int32 = _close
extern "io.h" val c_read : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ { t : same_length⟨t⟩ ; result : count⟨n⟩ } =
  "_read(f, t + p, (unsigned)(n < 0x40000000 ? n : 0x40000000)) + 0LL"
extern "io.h" val c_write : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ count⟨n⟩ =
  "_write(f, t + p, (unsigned)(n < 0x40000000 ? n : 0x40000000)) + 0LL"
#else
extern "unistd.h" type fd = int
extern "unistd.h" val number : ∀f∈fd, int32 = "f"
extern "unistd.h" val c_close : fd ⇒ꜝ int32 = close
extern "unistd.h" val c_read : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ { t : same_length⟨t⟩ ; result : count⟨n⟩ } =
  "read(f, t + p, n)"
extern "unistd.h" val c_write : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ count⟨n⟩ = "write(f, t + p, n)"
#endif

#if windows
extern "fcntl.h" val c_open_read : ∀s∈c_string, {} ⇒ꜝ fd = "_open(s, _O_RDONLY | _O_BINARY)"
extern "fcntl.h" val c_create : ∀s∈c_string, {} ⇒ꜝ fd = "_open(s, _O_WRONLY | _O_CREAT | _O_TRUNC | _O_BINARY, 0600)"
#else
extern "fcntl.h" val c_open_read : ∀s∈c_string, {} ⇒ꜝ fd = "open(s, O_RDONLY | O_CLOEXEC)"
extern "fcntl.h" val c_create : ∀s∈c_string, {} ⇒ꜝ fd = "open(s, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666)"
#endif

//// Files ///////////////////////////////////////////////////////////////////

type io_error = { code : int32 }

val opened : fd ⇒ fails⟨io_error⟩ →ꜝ fd = fun f fail {
  if number f <ᵢ₃₂ 0i32 { fail { code = errno {} } } else { f } }

val open_read : str ⇒ fails⟨io_error⟩ →ꜝ fd = fun name fail { let f = c_open_read (to_c name) {}; opened f fail }
// A new file, or an empty one if it exists.
val create : str ⇒ fails⟨io_error⟩ →ꜝ fd = fun name fail { let f = c_create (to_c name) {}; opened f fail }
val close_file : fd ⇒ꜝ {} = fun f { let _ = c_close f; {} }

type at_most⟨n⟩ = ∃c, c∈(uint64 | c ≤ n)

// Read at most [n] bytes, and put them in [t] from the position [p]. The result is 0 at the end of the file.
val read : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ fails⟨io_error⟩ →ꜝ { buffer : same_length⟨t⟩ ; count : at_most⟨n⟩ } =
  fun f t p n h fail {
    let r = c_read f t p n {}; let c = r.result;
    if c <ᵢ₆₄ 0i64 { fail { code = errno {} } } else { { buffer = r.t, count = i64_to_u64 c } } }

val write : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ fails⟨io_error⟩ →ꜝ at_most⟨n⟩ =
  fun f t p n h fail {
    let c = c_write f t p n {};
    if c <ᵢ₆₄ 0i64 { fail { code = errno {} } } else { i64_to_u64 c } }

//// Whole files /////////////////////////////////////////////////////////////

val end_of : ∀t∈str, ∀p∈uint64, p ≤ length t ⇒ room t p (length t - p) = fun t p h {
  let n = length t - p; use leq_refl64 n; qed }

val rec write_from : ∀o, sized64⟨o⟩ ⇒ fd ⇒ ∀t∈str, ∀p∈uint64, p ≤ length t ⇒ fails⟨io_error⟩ →ꜝ {} = fun k f t p h fail {
  let l = length t; let n = l - p; use end_of t p {};
  if n =? 0u64 { {} } else {
    let c = write f t p n {} fail; use shift_leq p l c {} {};
    case k {
      0u64     → fail { code = 0i32 }     // the system never writes anything
      k + 1u64 → let q = p + c; write_from k f t q {} fail } } }
val write_all : fd ⇒ str ⇒ fails⟨io_error⟩ →ꜝ {} = fun f t fail {
  let n = length t; use zero_leq64 n; write_from (sized n) f t 0u64 {} fail }

extern "string.h" val c_copy : ∀t u∈str, ∀n∈uint64, n ≤ length t ⇒ n ≤ length u ⇒ꜝ { t : same_length⟨t⟩ } = "memcpy(t, u, n)"

// The first [n] bytes of [u], in an array of [m] bytes.
val copy : uint64 ⇒ ∀u∈str, ∀n∈uint64, n ≤ length u ⇒ꜝ option⟨(∃b, b∈(str | n ≤ length b))⟩ = fun m u n h {
  let t : str = if m =? 0u64 { array_make 1u64 0u64 0u8 } else { array_make 0u64 (m - 1u64) 0u8 };
  if n ≤ length t { let r = c_copy t u n {} {}; some r.t } else { none } }

// The bytes after the first [p] ones, which are in [t]. There are at most [k] calls to the system.
val rec read_from : ∀o, sized64⟨o⟩ ⇒ fd ⇒ ∀t∈str, ∀p∈uint64, p ≤ length t ⇒ fails⟨io_error⟩ →ꜝ str = fun k f t p h fail {
  let l = length t; let n = l - p; use end_of t p {};
  if n =? 0u64 {
    case k {
      0u64     → fail { code = 0i32 }
      k + 1u64 →
        let m = l * 2u64 + 4096u64;
        case copy m t p {} { None → fail { code = 0i32 } | Some[u] → read_from k f u p {} fail } }
  } else {
    let r = read f t p n {} fail; let u = r.buffer; let c = r.count; use shift_leq p l c {} {};
    if c =? 0u64 { case copy p u p {} { None → fail { code = 0i32 } | Some[s] → s } }
    else {
      case k {
        0u64     → fail { code = 0i32 }
        k + 1u64 → let q = p + c; read_from k f u q {} fail } } } }

// All the bytes until the end. It is an error if this needs more than [limit] calls to the system.
val read_all : fd ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ str = fun f limit fail {
  let t = array_make 0u64 4095u64 0u8; let n = length t; use zero_leq64 n; read_from (sized limit) f t 0u64 {} fail }

// The file is closed after an error too.
val with_file : ∀a, fd ⇒ (fails⟨io_error⟩ →ꜝ a) ⇒ fails⟨io_error⟩ →ꜝ a = fun f body fail {
  let r = catch_io body (fun e { close_file f; fail e }); close_file f; r }
val read_file : str ⇒ fails⟨io_error⟩ →ꜝ str = fun name fail {
  let f = open_read name fail; with_file f (fun fail { read_all f 1000000000u64 fail }) fail }
val write_file : str ⇒ str ⇒ fails⟨io_error⟩ →ꜝ {} = fun name s fail {
  let f = create name fail; with_file f (fun fail { write_all f s fail }) fail }

// The name of an error, given by the system.
extern "string.h" val error_length : ∀e∈int32, {} ⇒ꜝ uint64 = "strlen(strerror(e))"
extern "string.h" val c_error : ∀t∈str, ∀e∈int32, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ } = "strncpy(t, strerror(e), n)"
val error_name : io_error ⇒ꜝ str = fun e {
  let n = error_length e.code {}; let t = array_make 1u64 n 32u8; let l = length t; use leq_refl64 l;
  let r = c_error t e.code l {}; r.t }
