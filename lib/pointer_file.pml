// The pictures of the mouse that the user has chosen: the files of Xcursor, which X11 and Wayland share.
include lib.bool
include lib.nat
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.uint8
include lib.array
include lib.string
include lib.chars
include lib.error
include lib.file
include lib.environment
include lib.wire
include lib.text
include lib.pointer

// The bytes are blue, green, red and the part that is drawn, which multiplies the other ones. [x] and [y] are the point of the picture that the mouse shows.
type pointer_picture = { width : uint64 ; height : uint64 ; x : uint64 ; y : uint64 ; bytes : str }
// The name of a set of pictures, and the wanted size.
type pointer_theme = { name : str ; size : uint64 }

// The names of a file, the new one first.
val file_names : pointer ⇒ list⟨str⟩ = fun k {
  case k {
    Arrow    → "default" :: "left_ptr" :: []
    Hand     → "pointer" :: "hand2" :: "hand1" :: []
    Beam     → "text" :: "xterm" :: []
    Grab     → "grab" :: "openhand" :: "fleur" :: []
    Sideways → "ew-resize" :: "sb_h_double_arrow" :: []
    Upright  → "ns-resize" :: "sb_v_double_arrow" :: [] } }

//// A file //////////////////////////////////////////////////////////////////

// The place of the picture whose size is the nearest one, or 0. The file has [n] parts, and 12 bytes for each one from [i].
val distance : uint64 ⇒ uint64 ⇒ uint64 = fun a b { if a ≤ b { b - a } else { a - b } }
val rec #loop nearest : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun n t size i best found {
  case n { 0u64 → found | n + 1u64 →
    let d = distance (get32 t (i + 4u64)) size;
    if get32 t i =? 4294770690u64 && (found =? 0u64 || d < best) { nearest n t size (i + 12u64) d (get32 t (i + 8u64)) } else { nearest n t size (i + 12u64) best found } } }
val picture_in : str ⇒ uint64 ⇒ option⟨pointer_picture⟩ = fun t size {
  if not (str_equal (slice t 0u64 4u64) "Xcur") { None } else {
    let n = get32 t 12u64; let i = nearest (sized (if n ≤ 1000u64 { n } else { 1000u64 })) t size (get32 t 4u64) 0u64 0u64;
    let w = get32 t (i + 16u64); let h = get32 t (i + 20u64); let start = i + get32 t i;
    if i =? 0u64 || w =? 0u64 || h =? 0u64 || 256u64 < w || 256u64 < h || length t < start + 4u64 * w * h { None } else {
      Some[{ width = w, height = h, x = get32 t (i + 24u64), y = get32 t (i + 28u64), bytes = slice t start (4u64 * w * h) }] } } }

//// The directories /////////////////////////////////////////////////////////

val directories : {} ⇒ꜝ list⟨str⟩ = fun _ {
  let l : list⟨str⟩ = "/usr/share/icons" :: "/usr/local/share/icons" :: "/usr/share/pixmaps" :: [];
  case variable "HOME" { None → l | Some[h] → concat (h :: "/.icons" :: []) :: concat (h :: "/.local/share/icons" :: []) :: l } }
val read_or_empty : str ⇒ꜝ str = fun name { delim { catch_io (fun fail { read_file name fail }) (fun e { "" }) } }
// The first picture that is in one of these files.
val rec first_picture : list⟨str⟩ ⇒ uint64 ⇒ꜝ option⟨pointer_picture⟩ = fun l size {
  case l { [] → None | name :: l → case picture_in (read_or_empty name) size { Some[p] → Some[p] | None → first_picture l size } } }
val rec files_in : str ⇒ list⟨str⟩ ⇒ list⟨str⟩ = fun d names { case names { [] → [] | name :: l → concat (d :: name :: []) :: files_in d l } }
val rec files_of : str ⇒ list⟨str⟩ ⇒ list⟨str⟩ ⇒ list⟨str⟩ = fun theme directories names {
  case directories { [] → [] | d :: l → app (files_in (concat (d :: "/" :: theme :: "/cursors/" :: [])) names) (files_of theme l names) } }
// The first theme that this one completes, or "".
val rec parent_theme : str ⇒ list⟨str⟩ ⇒ꜝ str = fun theme l {
  case l { [] → "" | d :: l →
    let t = read_or_empty (concat (d :: "/" :: theme :: "/index.theme" :: [])); let n = length t; let i = find t 0u64 "Inherits=";
    if i < n { let i = i + 9u64; part_of t i (skip (fun c { not (c =?₈ ',' || c =?₈ ';' || c =?₈ '\n' || c =?₈ ' ') }) t i) } else { parent_theme theme l } } }
val rec picture_of_theme : nat ⇒ pointer_theme ⇒ list⟨str⟩ ⇒ pointer ⇒ꜝ option⟨pointer_picture⟩ = fun n theme l k {
  case first_picture (files_of theme.name l (file_names k)) theme.size {
    Some[p] → Some[p]
    None    →
      case n { Zero → None | S[n] →
        let parent = parent_theme theme.name l; if length parent =? 0u64 { None } else { picture_of_theme n { name = parent, size = theme.size } l k } } } }

// What the user has chosen, or [t].
val chosen_theme : pointer_theme ⇒ꜝ pointer_theme = fun t {
  { name = case variable "XCURSOR_THEME" { Some[s] → s | None → t.name }
  , size = case variable "XCURSOR_SIZE" { Some[s] → let n = read_number 10u64 s 0u64; if n =? 0u64 { t.size } else { n } | None → t.size } } }
val default_theme : pointer_theme = { name = "default", size = 24u64 }
// A picture of the theme, or of the usual ones if it has none.
val pointer_picture_for : pointer_theme ⇒ pointer ⇒ꜝ option⟨pointer_picture⟩ = fun t k {
  let l = directories {}; let go = fun name { picture_of_theme 8 { name = name, size = t.size } l k };
  case go t.name { Some[p] → Some[p] | None → case go "default" { Some[p] → Some[p] | None → go "Adwaita" } } }
