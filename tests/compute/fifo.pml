include lib.nat
include lib.option
include lib.list
include examples.fifo
include tests.compute.print

// The same function used with two implementations of a signature.
val run : ∀t, fifo_sig_open⟨t⟩ ⇒ {} = fun s {
  let t:ο→ο such that s : fifo_sig_open⟨t⟩;
  let ops : list⟨ope⟨nat⟩⟩ = Push[1] :: Pop :: Push[2] :: Push[3] :: Push[4] :: [];
  let f : t⟨nat⟩ = apply_aux s s.empty ops;
  case s.pop f {
    None    → print "empty\n"
    Some[c] → println_nat c.1
  }
}
val t1 : {} = run fifo_simple_open
val t2 : {} = run fifo_pair_open

// The type of the queue is hidden.
val ops : list⟨ope⟨nat⟩⟩ = Push[1] :: Push[2] :: Pop :: []
val t3 : {} = print_o (apply fifo_simple ops)
val t4 : {} = print_o (apply fifo_pair ops)
