include lib.nat
include lib.bool
include lib.either
include lib.list
include tests.ramsey

val rec takes : ∀a, nat ⇒ stream⟨a⟩ → list⟨a⟩ = fun n s {
  case n {
    0    → []
    S[p] → let c = s {}; c.hd :: takes p c.tl
  }
}

type pure_stream⟨a⟩ = ν s, {} ⇒ { hd : a; tl : s }

// The result and the arguments have no continuation, so [delim] removes the effect.
val run_ramsey : (nat ⇒ nat ⇒ bool) ⇒ nat ⇒ pure_stream⟨nat⟩
                   ⇒ either⟨list⟨nat⟩,list⟨nat⟩⟩ = fun f n s {
  delim {
    case ramsey2 f s {
      InL[s] → let l = takes n s; InL[l]
      InR[s] → let l = takes n s; InR[l]
    }
  }
}

val rec naturals_from : nat ⇒ pure_stream⟨nat⟩ = fun n {
  fun _ { { hd = n, tl = naturals_from S[n] } }
}

val rec even : nat ⇒ bool = fun n {
  case n { 0 → true | S[p] → case p { 0 → false | S[p] → even p } }
}

// Are the elements of the list related two by two with the color [b] ?
val rec related : (nat ⇒ nat ⇒ bool) ⇒ bool ⇒ nat ⇒ list⟨nat⟩ ⇒ bool = fun f b x l {
  case l { [] → true | y::l → if (if b { f x y } else { not (f x y) }) { related f b x l } else { false } }
}
val rec mono : (nat ⇒ nat ⇒ bool) ⇒ bool ⇒ list⟨nat⟩ ⇒ bool = fun f b l {
  case l { [] → true | x::l → if related f b x l { mono f b l } else { false } }
}

val print_ramsey : (nat ⇒ nat ⇒ bool) ⇒ nat ⇒ {} = fun f n {
  delim {
    case run_ramsey f n (naturals_from 0) {
      InL[l] → print "true  "; print_bool (mono f true l); print " "; println_list print_nat l
      InR[l] → print "false "; print_bool (mono f false l); print " "; println_list print_nat l
    }
  }
}

val main : {} =
  print_ramsey (fun x y { true }) 4;
  print_ramsey (fun x y { false }) 4;
  print_ramsey (fun x y { even (x + y) }) 5;
  print_ramsey (fun x y { x * 2 ≥ y }) 4;
  print_ramsey (fun x y { even ((x * y + x + y) % 7) }) 4
