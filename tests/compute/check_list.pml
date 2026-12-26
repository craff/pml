// "check u for t" with t of type list⟨nat ⇒ nat⟩, seen as a list with its length.
include tests.test_check_sub
include lib.nat
include lib.list

val l : list⟨nat ⇒ nat⟩ = succ :: add 2 :: []
val rec app_all : ∀s, slist⟨nat ⇒ nat,s⟩ ⇒ nat ⇒ nat = fun l n {
  case l { [] → n | f::l → app_all l (f n) }
}
val v : vec⟨nat ⇒ nat,2⟩ = l
val t1 : {} = println_nat (app_all (id1a v) 1)
