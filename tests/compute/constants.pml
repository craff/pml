// Values that the compiler writes in the executable, with all the sorts of fields. They are
// read by functions whose arguments are not known.
include lib.bool
include lib.nat
include lib.option
include lib.list
include lib.either
include lib.uint64
include lib.uint64
include tests.compute.print

type point = { x : uint64 ; ok : bool ; l : list⟨nat⟩ }
val show_u64 : uint64 ⇒ {} = fun n { print_nat (to_nat n); print " " }
val show_nat : nat ⇒ {} = fun n { print_nat n; print " " }
val show_bool : bool ⇒ {} = fun b { if b { print "t " } else { print "f " } }
val rec iter : ∀a, (a ⇒ {}) ⇒ list⟨a⟩ ⇒ {} = fun f l {
  case l { [] → print "\n" | x::l → f x; iter f l }
}
val show_point : point ⇒ {} = fun p {
  show_u64 p.x; show_bool p.ok; iter show_nat p.l }

// polymorphic lists: small integers, big ones, constructors, blocks
val _ : {} = iter show_u64 (1u64 :: 5u64 :: 0u64 :: [])
val _ : {} = iter (fun n { show_u64 (n / 4611686018427387904u64) })
                  (13835058055282163712u64 :: 4611686018427387905u64 :: [])
val _ : {} = iter show_bool (true :: false :: true :: [])
val _ : {} = iter show_nat (0 :: 3 :: 1 :: [])
val _ : {} = iter show_point ({ x = 3u64, ok = true, l = 1 :: 2 :: [] }
                              :: { x = 40u64, ok = false, l = [] } :: [])

// both sorts of fields in the same place
type rec shape = [ Empty ; Num of uint64 ; Point of point ; Two of { a : shape ; n : uint64 } ]
val rec show_shape : shape ⇒ {} = fun s {
  case s {
    Empty    → print "empty\n"
    Num[n]   → show_u64 n; print "\n"
    Point[p] → show_point p
    Two[c]   → show_u64 c.n; show_shape c.a
  }
}
val shapes : list⟨shape⟩ = Two[{ a = Two[{ a = Num[4u64], n = 2u64 }], n = 1u64 }] :: Empty ::
                           Point[{ x = 2u64, ok = true, l = 4 :: [] }] :: []
val _ : {} = iter show_shape shapes

// computed by the compiler: functions, recursion, operations
val rec squares : nat ⇒ uint64 ⇒ list⟨uint64⟩ = fun n x {
  case n { Zero → [] | S[n] → (x * x) :: squares n (x + 1u64) }
}
val _ : {} = iter show_u64 (squares 5 1u64)
// records of functions
type ops = { f : nat ⇒ nat ; g : nat ⇒ nat }
val both : ops = { f = succ, g = dble }
val twice : ops ⇒ nat ⇒ nat = fun o n { o.g (o.f (o.g n)) }
val _ : {} = show_nat (twice both 2); show_nat (twice { f = dble, g = succ } 2); print "\n"

// A constant is not updated: here, there must be a new list for each call.
val rec incr : list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun l {
  case l { [] → [] | x::r → update l ((x + 1u64) :: incr r) }
}
val fresh : uint64 ⇒ list⟨uint64⟩ = fun x { incr (incr (7u64 :: 8u64 :: [])) }
val rec repeat : nat ⇒ {} = fun n {
  case n { Zero → {} | S[n] → iter show_u64 (fresh 0u64); repeat n }
}
val _ : {} = repeat 3

// Constants in a field, or as a result. The second one is sometimes updated.
type pair = { a : list⟨uint64⟩ ; b : uint64 }
val with_list : uint64 ⇒ pair = fun x { { a = 1u64 :: 2u64 :: [], b = x } }
val first : uint64 ⇒ list⟨uint64⟩ = fun x { if x =? 0u64 { 3u64 :: 4u64 :: [] } else { x :: [] } }
val show_all : uint64 ⇒ {} = fun x {
  let p = with_list x;
  iter show_u64 p.a; show_u64 p.b; iter show_u64 (incr (first x)); iter show_u64 (first x)
}
val _ : {} = show_all 0u64; show_all 5u64; show_all 0u64
