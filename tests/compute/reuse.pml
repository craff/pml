include lib.bool
include lib.nat
include lib.list
include lib.either

// Records that can be written in the block of an older one, or not: see the option
// --temporal.
type r = { a : bool; b : bool }

val print_r : r ⇒ {} = fun r {
  if r.a { print "t" } else { print "f" }; if r.b { print "t\n" } else { print "f\n" }
}

// Yes: at each step, the old record is not used any more.
val rec loop : nat ⇒ r ⇒ r = fun k r {
  case k { 0 → r | S[p] → loop p {a = xor r.a r.b, b = not r.b} }
}
// Yes: only the field that does not change is read after.
val rec same : nat ⇒ r ⇒ bool = fun k r {
  case k { 0 → r.a | S[p] → let s = {a = not r.a, b = r.b}; xor (same p s) r.b }
}
// No: the field that changes is read after.
val rec later : nat ⇒ r ⇒ bool = fun k r {
  case k { 0 → r.a | S[p] → let s = {a = not r.a, b = r.b}; xor (later p s) r.a }
}
// No: the function that calls this one reads the record after.
val change : r ⇒ r = fun r { {a = not r.a, b = not r.b} }
val twice : r ⇒ bool = fun r { let s = change r; let t = change r; xor s.a t.b }
// No: the record is read again when the continuation is restored.
val again : r ⇒ bool = fun r {
  delim {
    let k : either⟨bool → bool, bool⟩ = save k { InL[fun x { restore k InR[x] }] };
    let s = {a = xor r.a r.b, b = not r.b};
    case k { InL[f] → f s.a | InR[x] → xor x (xor s.a s.b) }
  }
}
// Yes for the end of the list, which is only in the first one.
val rec insert : bool ⇒ list⟨bool⟩ ⇒ list⟨bool⟩ = fun e l {
  case l { [] → e :: [] | x::l' → if x { e :: l } else { x :: insert e l' } }
}
val rec count : list⟨bool⟩ ⇒ bool = fun l {
  case l { [] → true | x::l → xor (not x) (count l) }
}
close loop same later change twice insert count

val main : {} =
  print_r (loop 10 {a = true, b = true});
  print_r {a = same 5 {a = true, b = true}, b = later 5 {a = true, b = true}};
  print_r {a = twice {a = true, b = false}, b = again {a = true, b = false}};
  print_r {a = count (insert true (false :: false :: true :: [])), b = false}
