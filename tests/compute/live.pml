// Dead code: use --check-flow --log w to see it.
include lib.nat
include lib.list
include tests.compute.print

// The field dbg is never read, and the function it contains is dead.
val step : nat ⇒ { res : nat ; dbg : nat ⇒ nat } =
  fun n { { res = n + 1, dbg = fun m { m * n } } }
val t1 : {} = println_nat (step 3).res

// The second component of pairs is only read by snd, which is not used.
val fst : ∀a b, a × b ⇒ a = fun p { p.1 }
val snd : ∀a b, a × b ⇒ b = fun p { p.2 }
val sum : nat ⇒ nat × nat = fun n { (n + n, n * n) }
val t2 : {} = println_nat (fst (sum 3))

// The case Neg is dead, and log is only used there.
type op = [ Pos of nat ; Neg of nat ]
val log : nat ⇒ nat = fun n { n + 100 }
val run : op ⇒ nat = fun o { case o { Pos[n] → n | Neg[n] → log n } }
val t3 : {} = println_nat (run Pos[2])

// Records inside constructors and lists.
type item = { name : nat ; price : nat }
val items : list⟨item⟩ = { name = 1, price = 2 } :: { name = 3, price = 4 } :: []
val t4 : {} = println_nat (fold_left (fun acc i { acc + i.price }) 0 items)
