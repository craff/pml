// The options of a program. This one is started without arguments.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.string
include lib.chars
include lib.file
include lib.text
include lib.arguments

type asked = { file : str ; size : uint64 ; quick : bool }
val first : asked = { file = "", size = 10u64, quick = false }
val choices : list⟨choice_of⟨asked⟩⟩ =
  { name = "size", wanted = "a number", help = "the size", act = fun t s { let n = read_number 10u64 t 0u64; if n =? 0u64 { None } else { Some[{ file = s.file, size = n, quick = s.quick }] } } }
  :: { name = "quick", wanted = "", help = "go faster", act = fun _ s { Some[{ file = s.file, size = s.size, quick = true }] } } :: []
val read : list⟨str⟩ ⇒ chosen⟨asked⟩ = fun l { read_options choices (fun f s { { file = f, size = s.size, quick = s.quick } }) l first }
val is_chosen : chosen⟨asked⟩ ⇒ str ⇒ uint64 ⇒ bool ⇒ bool = fun r f n q {
  case r { Chosen[s] → str_equal s.file f && s.size =? n && (if q { s.quick } else { not s.quick }) | Help → false | Mistake[_] → false } }
val is_mistake : chosen⟨asked⟩ ⇒ str ⇒ bool = fun r t { case r { Mistake[m] → str_equal m t | Chosen[_] → false | Help → false } }
val is_help : chosen⟨asked⟩ ⇒ bool = fun r { case r { Help → true | Chosen[_] → false | Mistake[_] → false } }

val main : {} =
  let none : bool = case arguments {} { [] → true | _ :: _ → false };
  let good = is_chosen (read []) "" 10u64 false && is_chosen (read ("a.surf" :: [])) "a.surf" 10u64 false
    && is_chosen (read ("--quick" :: "a.surf" :: "--size" :: "12" :: [])) "a.surf" 12u64 true && is_help (read ("--quick" :: "--help" :: []));
  let bad = is_mistake (read ("--other" :: [])) "there is no option --other" && is_mistake (read ("--size" :: [])) "--size needs a number"
    && is_mistake (read ("--size" :: "x" :: [])) "--size x: this should be a number";
  let help = str_equal (help_text "test [options]" choices) "test [options]\n  --size a number\n      the size\n  --quick\n      go faster\n  --help\n      this text\n";
  if none && good && bad && help { print "ok\n" } else { print "wrong\n" }
