// Names of files and directories, for all the systems. The errors are the ones of lib/file.pml.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.int32
include lib.int64
include lib.uint8
include lib.array
include lib.string
include lib.chars
include lib.error
include lib.file

// The names in a directory are first in memory of C: their size, or the opposite of the number of an error, then each
// name with a zero at its end.
#if windows
extern "io.h direct.h errno.h stdio.h" val c_remove_file : ∀s∈c_string, {} ⇒ꜝ int32 = "_unlink(s) ? errno : 0"
extern "windows.h" val c_rename : ∀s t∈c_string, {} ⇒ꜝ int32 =
  "MoveFileExA(s, t, MOVEFILE_REPLACE_EXISTING) ? 0 : GetLastError() == ERROR_FILE_NOT_FOUND || GetLastError() == ERROR_PATH_NOT_FOUND ? 2 : 13"
extern "direct.h errno.h" val c_make_directory : ∀s∈c_string, {} ⇒ꜝ int32 = "_mkdir(s) ? errno : 0"
extern "direct.h errno.h" val c_remove_directory : ∀s∈c_string, {} ⇒ꜝ int32 = "_rmdir(s) ? errno : 0"
extern "stdlib.h" type names = "char *"
extern "io.h errno.h stdint.h stdlib.h string.h" val c_names : ∀s∈c_string, {} ⇒ꜝ names =
  "({ size_t n = 8, m = 4096 + strlen(s); char *q = (char *)malloc(m); int e = 0; intptr_t d = -1; struct __finddata64_t f;
      if (q) { strcpy(q, s); strcat(q, \"\\\\*\"); d = _findfirst64(q, &f); if (d == -1) e = errno; }
      if (d != -1) {
        do {
          size_t l = strlen(f.name) + 1;
          if (!strcmp(f.name, \".\") || !strcmp(f.name, \"..\")) continue;
          if (n + l > m) { char *r = (char *)realloc(q, m = 2 * m + l); if (!r) { e = ENOMEM; break; } q = r; }
          memcpy(q + n, f.name, l); n += l;
        } while (!_findnext64(d, &f));
        _findclose(d); }
      if (q) *(int64_t *)q = e ? -(int64_t)e : (int64_t)(n - 8);
      q; })"
#else
extern "unistd.h errno.h" val c_remove_file : ∀s∈c_string, {} ⇒ꜝ int32 = "unlink(s) ? errno : 0"
extern "stdio.h errno.h" val c_rename : ∀s t∈c_string, {} ⇒ꜝ int32 = "rename(s, t) ? errno : 0"
extern "sys/stat.h errno.h" val c_make_directory : ∀s∈c_string, {} ⇒ꜝ int32 = "mkdir(s, 0777) ? errno : 0"
extern "unistd.h errno.h" val c_remove_directory : ∀s∈c_string, {} ⇒ꜝ int32 = "rmdir(s) ? errno : 0"
extern "stdlib.h" type names = "char *"
extern "dirent.h errno.h stdint.h stdlib.h string.h" val c_names : ∀s∈c_string, {} ⇒ꜝ names =
  "({ size_t n = 8, m = 4096; char *q = (char *)malloc(m); int e = 0; DIR *d = 0; struct dirent *f;
      if (q && !(d = opendir(s))) e = errno;
      if (d) {
        while (errno = 0, f = readdir(d)) {
          size_t l = strlen(f->d_name) + 1;
          if (!strcmp(f->d_name, \".\") || !strcmp(f->d_name, \"..\")) continue;
          if (n + l > m) { char *r = (char *)realloc(q, m = 2 * m + l); if (!r) { e = ENOMEM; break; } q = r; }
          memcpy(q + n, f->d_name, l); n += l; }
        if (!e) e = errno;
        closedir(d); }
      if (q) *(int64_t *)q = e ? -(int64_t)e : (int64_t)(n - 8);
      q; })"
#endif
extern "errno.h stdint.h" val c_names_size : ∀q∈names, {} ⇒ꜝ int64 = "q ? *(int64_t *)q : -ENOMEM"
extern "string.h" val c_names_copy : ∀t∈str, ∀q∈names, ∀n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ } = "memcpy(t, q + 8, n)"
extern "stdlib.h" val c_names_free : ∀q∈names, {} ⇒ꜝ int32 = "({ free(q); 0; })"

val done : int32 ⇒ fails⟨io_error⟩ →ꜝ {} = fun e fail { if e =?ᵢ₃₂ 0i32 { {} } else { fail { code = e } } }

val remove_file : str ⇒ fails⟨io_error⟩ →ꜝ {} = fun name fail { done (c_remove_file (to_c name) {}) fail }
// A file that has the new name is replaced.
val rename : str ⇒ str ⇒ fails⟨io_error⟩ →ꜝ {} = fun old new fail { done (c_rename (to_c old) (to_c new) {}) fail }
val make_directory : str ⇒ fails⟨io_error⟩ →ꜝ {} = fun name fail { done (c_make_directory (to_c name) {}) fail }
// It must be empty.
val remove_directory : str ⇒ fails⟨io_error⟩ →ꜝ {} = fun name fail { done (c_remove_directory (to_c name) {}) fail }

// The names of [t], where each of them has a zero at its end, until the position [k]. The last one goes until [e], and [l] are
// the names after it.
val name_in : str ⇒ uint64 ⇒ uint64 ⇒ str = fun t i e {
  if i < e { array_init 0u64 (e - i - 1u64) (fun j { at t (i + j) }) } else { array_make 1u64 0u64 0u8 } }
val rec #loop split_names : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ list⟨str⟩ ⇒ list⟨str⟩ = fun k t e l {
  case k {
    0u64     → name_in t 0u64 e :: l
    k + 1u64 →
      let i = k.int + 1u64;
      if at t i =?₈ 0u8 { let l : list⟨str⟩ = name_in t (i + 1u64) e :: l; split_names k t i l } else { split_names k t e l } } }

// The names in a directory, without "." and "..", in the order of the system.
val names_in : str ⇒ fails⟨io_error⟩ →ꜝ list⟨str⟩ = fun name fail {
  let q = c_names (to_c name) {}; let r = c_names_size q {};
  if r <ᵢ₆₄ 0i64 { let _ = c_names_free q {}; fail (error_of r) } else {
    let n = i64_to_u64 r;
    if n < 2u64 { let _ = c_names_free q {}; [] } else {
      let t = array_make 0u64 (n - 1u64) 0u8;
      if n ≤ length t { let c = c_names_copy t q n {}; let _ = c_names_free q {}; split_names (sized (n - 2u64)) c.t (n - 1u64) [] }
      else { let _ = c_names_free q {}; [] } } } }
