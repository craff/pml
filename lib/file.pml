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
val whole_room : ∀t∈str, room t 0u64 (length t) = fun t {
  let l = length t; use zero_leq64 l; use leq_refl64 l; use sub_zero64 l; qed }
val first_room : ∀t∈str, ∀n∈uint64, n ≤ length t ⇒ room t 0u64 n = fun t n h {
  let l = length t; use zero_leq64 l; use sub_zero64 l; qed }
val next_room : ∀t∈str, ∀p n m∈uint64, room t p n ⇒ m ≤ n ⇒ room t (p + m) (n - m) = fun t p n m h1 h2 {
  let l = length t; use rest_leq p n m l {} {} {}; qed }
// Number of bytes, or for an error the opposite of its number.
type count⟨n⟩ = ∃r, r∈(int64 | r <ᵢ₆₄ 0i64 || i64_to_u64 r ≤ n)

// The number of the error is in the result: something else could change [errno] before it is read.
#if windows
extern "io.h" type fd = int
extern "io.h" val number : ∀f∈fd, int32 = "f"
extern "io.h" val c_close : fd ⇒ꜝ int32 = _close
extern "io.h errno.h" val c_read :
  ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ { t : same_length⟨t⟩ ; result : count⟨n⟩ } =
  "({ long long r = _read(f, t + p, (unsigned)(n < 0x40000000 ? n : 0x40000000)); r < 0 ? -errno : r; })"
extern "io.h errno.h" val c_write : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ count⟨n⟩ =
  "({ long long r = _write(f, t + p, (unsigned)(n < 0x40000000 ? n : 0x40000000)); r < 0 ? -errno : r; })"
#else
extern "unistd.h" type fd = int
extern "unistd.h" val number : ∀f∈fd, int32 = "f"
extern "unistd.h" val c_close : fd ⇒ꜝ int32 = close
extern "unistd.h errno.h" val c_read :
  ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ { t : same_length⟨t⟩ ; result : count⟨n⟩ } =
  "({ ssize_t r = read(f, t + p, n); r < 0 ? -errno : r; })"
extern "unistd.h errno.h" val c_write : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ꜝ count⟨n⟩ =
  "({ ssize_t r = write(f, t + p, n); r < 0 ? -errno : r; })"
#endif

#if windows
extern "fcntl.h io.h errno.h" val c_open_read : ∀s∈c_string, {} ⇒ꜝ fd =
  "({ int r = _open(s, _O_RDONLY | _O_BINARY); r < 0 ? -errno : r; })"
extern "fcntl.h io.h errno.h sys/types.h sys/stat.h" val c_open_regular : ∀s∈c_string, {} ⇒ꜝ fd =
  "({ struct _stat64 d; int r = _open(s, _O_RDONLY | _O_BINARY);
      if (r < 0) r = -errno; else if (_fstat64(r, &d) || (d.st_mode & _S_IFMT) != _S_IFREG) { _close(r); r = -EINVAL; }
      r; })"
extern "fcntl.h io.h errno.h" val c_create : ∀s∈c_string, {} ⇒ꜝ fd =
  "({ int r = _open(s, _O_WRONLY | _O_CREAT | _O_TRUNC | _O_BINARY, 0600); r < 0 ? -errno : r; })"
extern "fcntl.h io.h errno.h" val c_append : ∀s∈c_string, {} ⇒ꜝ fd =
  "({ int r = _open(s, _O_WRONLY | _O_CREAT | _O_APPEND | _O_BINARY, 0600); r < 0 ? -errno : r; })"
extern "fcntl.h io.h stdio.h" val c_standard : ∀n∈int32, {} ⇒ꜝ fd = "({ if (n == 1) fflush(stdout); _setmode(n, _O_BINARY); n; })"
extern "sys/types.h sys/stat.h errno.h" val c_file_size : ∀f∈fd, {} ⇒ꜝ int64 =
  "({ struct _stat64 s; _fstat64(f, &s) ? -errno : (s.st_mode & _S_IFMT) == _S_IFREG ? s.st_size : -EINVAL; })"
extern "sys/types.h sys/stat.h" val c_file_date : ∀f∈fd, {} ⇒ꜝ uint64 =
  "({ struct _stat64 s; _fstat64(f, &s) || s.st_mtime < 0 ? 0 : (unsigned long long)s.st_mtime; })"
extern "io.h stdio.h errno.h" val c_seek : ∀f∈fd, ∀p∈int64, {} ⇒ꜝ int64 =
  "({ long long r = _lseeki64(f, p, SEEK_SET); r < 0 ? -errno : r; })"
extern "sys/types.h sys/stat.h" val c_is_directory : ∀s∈c_string, {} ⇒ꜝ int32 =
  "({ struct _stat64 d; !_stat64(s, &d) && (d.st_mode & _S_IFMT) == _S_IFDIR ? 1 : 0; })"
#else
extern "fcntl.h errno.h" val c_open_read : ∀s∈c_string, {} ⇒ꜝ fd =
  "({ int r = open(s, O_RDONLY | O_CLOEXEC); r < 0 ? -errno : r; })"
// O_NONBLOCK: to open a pipe waits for the program at the other side.
extern "fcntl.h errno.h unistd.h sys/stat.h" val c_open_regular : ∀s∈c_string, {} ⇒ꜝ fd =
  "({ struct stat d; int r = open(s, O_RDONLY | O_CLOEXEC | O_NONBLOCK);
      if (r < 0) r = -errno; else if (fstat(r, &d) || !S_ISREG(d.st_mode)) { close(r); r = -EINVAL; }
      r; })"
extern "fcntl.h errno.h" val c_create : ∀s∈c_string, {} ⇒ꜝ fd =
  "({ int r = open(s, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666); r < 0 ? -errno : r; })"
extern "fcntl.h errno.h" val c_append : ∀s∈c_string, {} ⇒ꜝ fd =
  "({ int r = open(s, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0666); r < 0 ? -errno : r; })"
extern "stdio.h" val c_standard : ∀n∈int32, {} ⇒ꜝ fd = "({ if (n == 1) fflush(stdout); n; })"
extern "sys/stat.h errno.h" val c_file_size : ∀f∈fd, {} ⇒ꜝ int64 =
  "({ struct stat s; fstat(f, &s) ? -errno : S_ISREG(s.st_mode) ? (int64_t)s.st_size : S_ISDIR(s.st_mode) ? -EISDIR : -EINVAL; })"
extern "sys/stat.h stdint.h" val c_file_date : ∀f∈fd, {} ⇒ꜝ uint64 =
  "({ struct stat s; fstat(f, &s) || s.st_mtime < 0 ? 0 : (uint64_t)s.st_mtime; })"
extern "sys/types.h unistd.h errno.h" val c_seek : ∀f∈fd, ∀p∈int64, {} ⇒ꜝ int64 =
  "({ off_t r = lseek(f, p, SEEK_SET); r < 0 ? -errno : r; })"
extern "sys/stat.h" val c_is_directory : ∀s∈c_string, {} ⇒ꜝ int32 = "({ struct stat d; !stat(s, &d) && S_ISDIR(d.st_mode) ? 1 : 0; })"
#endif

//// Files ///////////////////////////////////////////////////////////////////

type io_error = { code : int32 }
val error_of : int64 ⇒ io_error = fun r { { code = 0i32 -ᵢ₃₂ i32_of_i64 r } }
// Is there no file with this name that the program can read? The other errors are for instance too many open files.
#if windows
extern "errno.h" val c_no_file : ∀e∈int32, int32 =
  "e == ENOENT || e == ENOTDIR || e == EACCES || e == EINVAL || e == ENAMETOOLONG ? 1 : 0"
#else
extern "errno.h" val c_no_file : ∀e∈int32, int32 =
  "e == ENOENT || e == ENOTDIR || e == EACCES || e == EINVAL || e == ENAMETOOLONG || e == ELOOP || e == ENXIO ? 1 : 0"
#endif
val is_no_file : io_error ⇒ bool = fun e { if c_no_file e.code =?ᵢ₃₂ 0i32 { false } else { true } }

val opened : fd ⇒ fails⟨io_error⟩ →ꜝ fd = fun f fail {
  let n = number f; if n <ᵢ₃₂ 0i32 { fail { code = 0i32 -ᵢ₃₂ n } } else { f } }

val open_read : str ⇒ fails⟨io_error⟩ →ꜝ fd = fun name fail { let f = c_open_read (to_c name) {}; opened f fail }
// The same, when a directory, a pipe or a device is an error. It never waits for another program.
val open_regular : str ⇒ fails⟨io_error⟩ →ꜝ fd = fun name fail { let f = c_open_regular (to_c name) {}; opened f fail }
// A new file, or an empty one if it exists.
val create : str ⇒ fails⟨io_error⟩ →ꜝ fd = fun name fail { let f = c_create (to_c name) {}; opened f fail }
// What is written goes at the end of the file, which is created if it does not exist.
val append_to : str ⇒ fails⟨io_error⟩ →ꜝ fd = fun name fail { let f = c_append (to_c name) {}; opened f fail }

// The files that are open when the program starts. They must not be closed. What [print] has written goes out before the
// result of [standard_output]: call it again after another [print].
val standard_input : {} ⇒ꜝ fd = fun _ { c_standard 0i32 {} }
val standard_output : {} ⇒ꜝ fd = fun _ { c_standard 1i32 {} }
val standard_error : {} ⇒ꜝ fd = fun _ { c_standard 2i32 {} }

val close_file : fd ⇒ꜝ {} = fun f { let _ = c_close f; {} }

// The number of bytes. It is an error if this is not a file, but for instance a directory.
val file_size : fd ⇒ fails⟨io_error⟩ →ꜝ uint64 = fun f fail {
  let n = c_file_size f {}; if n <ᵢ₆₄ 0i64 { fail (error_of n) } else { i64_to_u64 n } }

// The number of seconds from 1970 to the last change, or 0 if it is unknown.
val file_date : fd ⇒ꜝ uint64 = fun f { c_file_date f {} }
// The next byte to read or to write is the number [p].
val seek : fd ⇒ uint64 ⇒ fails⟨io_error⟩ →ꜝ {} = fun f p fail {
  let r = c_seek f (i64_of_u64 p) {}; if r <ᵢ₆₄ 0i64 { fail (error_of r) } else { {} } }
val is_directory : str ⇒ꜝ bool = fun name { let r = c_is_directory (to_c name) {}; if r =?ᵢ₃₂ 0i32 { false } else { true } }

type at_most⟨n⟩ = ∃c, c∈(uint64 | c ≤ n)

// Read at most [n] bytes, and put them in [t] from the position [p]. The result is 0 at the end of the file.
val read : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ fails⟨io_error⟩ →ꜝ { buffer : same_length⟨t⟩ ; count : at_most⟨n⟩ } =
  fun f t p n h fail {
    let r = c_read f t p n {}; let c = r.result;
    if c <ᵢ₆₄ 0i64 { fail (error_of c) } else { { buffer = r.t, count = i64_to_u64 c } } }

val write : ∀f∈fd, ∀t∈str, ∀p n∈uint64, room t p n ⇒ fails⟨io_error⟩ →ꜝ at_most⟨n⟩ =
  fun f t p n h fail {
    let c = c_write f t p n {};
    if c <ᵢ₆₄ 0i64 { fail (error_of c) } else { i64_to_u64 c } }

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

// The first [n] bytes of [u], in an array of [m] bytes. This is not an option: the compiler follows the values by their type, and an array can only be
// changed in place if it is not with other ones.
type copied⟨n:τ⟩ = [ Too_small ; Copied of (∃b, b∈(str | n ≤ length b)) ]
val copy : uint64 ⇒ ∀u∈str, ∀n∈uint64, n ≤ length u ⇒ꜝ copied⟨n⟩ = fun m u n h {
  let t : str = if m =? 0u64 { array_make 1u64 0u64 0u8 } else { array_make 0u64 (m - 1u64) 0u8 };
  if n ≤ length t { let r = c_copy t u n {} {}; Copied[r.t] } else { Too_small } }

// The bytes after the first [p] ones, which are in [t]. There are at most [k] calls to the system.
val rec read_from : ∀o, sized64⟨o⟩ ⇒ fd ⇒ ∀t∈str, ∀p∈uint64, p ≤ length t ⇒ fails⟨io_error⟩ →ꜝ str = fun k f t p h fail {
  let l = length t; let n = l - p; use end_of t p {};
  if n =? 0u64 {
    case k {
      0u64     → fail { code = 0i32 }
      k + 1u64 →
        let m = l * 2u64 + 4096u64;
        case copy m t p {} { Too_small → fail { code = 0i32 } | Copied[u] → read_from k f u p {} fail } }
  } else {
    let r = read f t p n {} fail; let u = r.buffer; let c = r.count; use shift_leq p l c {} {};
    if c =? 0u64 { case copy p u p {} { Too_small → fail { code = 0i32 } | Copied[s] → s } }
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

val append_file : str ⇒ str ⇒ fails⟨io_error⟩ →ꜝ {} = fun name s fail {
  let f = append_to name fail; with_file f (fun fail { write_all f s fail }) fail }

// The name of an error, given by the system.
#if windows
// The numbers after 10000 are for the sockets.
extern "winsock2.h string.h" val error_length : ∀e∈int32, {} ⇒ꜝ uint64 =
  "({ char m[512]; e < 10000 ? strlen(strerror(e))
      : FormatMessageA(FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_IGNORE_INSERTS, 0, (DWORD)e, 0, m, sizeof m, 0); })"
extern "winsock2.h string.h" val c_error : ∀t∈str, ∀e∈int32, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ } =
  "({ char m[512];
      if (e >= 10000)
        FormatMessageA(FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_IGNORE_INSERTS, 0, (DWORD)e, 0, m, sizeof m, 0);
      strncpy(t, e < 10000 ? strerror(e) : m, n); })"
#else
extern "string.h" val error_length : ∀e∈int32, {} ⇒ꜝ uint64 = "strlen(strerror(e))"
extern "string.h" val c_error : ∀t∈str, ∀e∈int32, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ } = "strncpy(t, strerror(e), n)"
#endif
val error_name : io_error ⇒ꜝ str = fun e {
  let n = error_length e.code {}; let t = array_make 1u64 n 32u8; let l = length t; use leq_refl64 l;
  let r = c_error t e.code l {}; r.t }
