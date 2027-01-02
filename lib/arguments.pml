// What is written after the name of the program, and the options that start with "--".
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.uint64_rec
include lib.uint8
include lib.array
include lib.string
include lib.chars
include lib.file

extern "lib/arguments.h" val c_argument_count : {} ⇒ꜝ uint64 = "(unsigned long long)pml_arguments_count"
extern "lib/arguments.h string.h" val c_argument_size : ∀i∈uint64, {} ⇒ꜝ uint64 = "(i < (unsigned long long)pml_arguments_count ? (unsigned long long)strlen(pml_arguments[i]) : 0)"
extern "lib/arguments.h string.h" val c_argument_copy : ∀t∈str, ∀i n∈uint64, n ≤ length t ⇒ꜝ { t : same_length⟨t⟩ } =
  "({ if (i < (unsigned long long)pml_arguments_count) strncpy(t, pml_arguments[i], n); })"

val argument : uint64 ⇒ꜝ str = fun i {
  let n = c_argument_size i {};
  if n =? 0u64 { "" } else { let t = array_make 0u64 (n - 1u64) 0u8; if n ≤ length t { let r = c_argument_copy t i n {}; r.t } else { "" } } }
val rec arguments_from : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ list⟨str⟩ ⇒ꜝ list⟨str⟩ = fun k first l {
  case k { 0u64 → l | k + 1u64 → let s = argument (first + k.int); arguments_from k first (s :: l) } }
// The arguments, without the name of the program.
val arguments : {} ⇒ꜝ list⟨str⟩ = fun _ { let n = c_argument_count {}; if 1u64 < n { arguments_from (sized (n - 1u64)) 1u64 [] } else { [] } }

//// Options /////////////////////////////////////////////////////////////////

// What the options change is of type [s]. [wanted] is the name of the argument of the option in the help, or "" if it has none: then it receives "".
// The result is nothing if the argument is wrong.
type choice_of⟨s⟩ = { name : str ; wanted : str ; help : str ; act : str ⇒ s ⇒ option⟨s⟩ }
type chosen⟨s⟩ = [ Chosen of s ; Help ; Mistake of str ]
val rec find_choice : ∀s, list⟨choice_of⟨s⟩⟩ ⇒ str ⇒ option⟨choice_of⟨s⟩⟩ = fun l n {
  case l { [] → None | c :: l → if str_equal (concat ("--" :: c.name :: [])) n { Some[c] } else { find_choice l n } } }
val is_long_option : str ⇒ bool = fun s { at s 0u64 =?₈ '-' && at s 1u64 =?₈ '-' }
// [other] receives what is not an option, for example the name of a file.
val rec read_options : ∀s, list⟨choice_of⟨s⟩⟩ ⇒ (str ⇒ s ⇒ s) ⇒ list⟨str⟩ ⇒ s ⇒ chosen⟨s⟩ = fun choices other l s {
  case l { [] → Chosen[s] | a :: l →
    if str_equal a "--help" { Help } else {
    if not (is_long_option a) { read_options choices other l (other a s) } else {
      case find_choice choices a { None → Mistake[concat ("there is no option " :: a :: [])] | Some[c] →
        if length c.wanted =? 0u64 { case c.act "" s { None → Mistake[a] | Some[s] → read_options choices other l s } } else {
          case l { [] → Mistake[concat (a :: " needs " :: c.wanted :: [])] | b :: l →
            case c.act b s { None → Mistake[concat (a :: " " :: b :: ": this should be " :: c.wanted :: [])] | Some[s] → read_options choices other l s } } } } } } } }
val rec choices_text : ∀s, list⟨choice_of⟨s⟩⟩ ⇒ list⟨str⟩ = fun l {
  case l { [] → [] | c :: l → "  --" :: c.name :: (if length c.wanted =? 0u64 { "" } else { " " }) :: c.wanted :: "\n      " :: c.help :: "\n" :: choices_text l } }
// [first] is the first line, for example "surf [options] [scene]".
val help_text : ∀s, str ⇒ list⟨choice_of⟨s⟩⟩ ⇒ str = fun first l { concat (first :: "\n" :: app (choices_text l) ("  --help\n      this text\n" :: [])) }
