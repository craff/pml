// The same functions and blocks for machine integers and for other values.
include lib.bool
include lib.nat
include lib.list
include lib.uint64
include lib.uint64_proofs

val rec print_digits : nat ⇒ uint64 ⇒ {} = fun k n {
  case k {
    Zero → {}
    S[k] → if n =? 0u64 { {} } else {
      print_digits k (n / 2u64);
      if n % 2u64 =? 0u64 { print "0" } else { print "1" } }
  }
}
val show_u64 : uint64 ⇒ {} = fun n { print "b"; print_digits 64 n; print "\n" }


// Lists.
val rec rev_app : ∀a, list⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ =
  fun l acc { case l { [] → acc | x::l → rev_app l (x::acc) } }
val rec map2 : ∀a b, (a ⇒ b) ⇒ list⟨a⟩ ⇒ list⟨b⟩ =
  fun f l { case l { [] → [] | x::l → let y = f x; y :: map2 f l } }
val rec fold : ∀a b, (a ⇒ b ⇒ a) ⇒ a ⇒ list⟨b⟩ ⇒ a =
  fun f a l { case l { [] → a | x::l → fold f (f a x) l } }
val rec ints : nat ⇒ uint64 ⇒ list⟨uint64⟩ =
  fun k n { case k { Zero → [] | S[k] → n :: ints k (n * 3u64) } }
val rec nats : nat ⇒ list⟨nat⟩ = fun k { case k { Zero → [] | S[p] → k :: nats p } }
val horner : uint64 ⇒ uint64 ⇒ uint64 = fun a x { a * 7u64 + x }
val _ : {} = show_u64 (fold horner 1u64 (rev_app (ints 20 5u64) []))
val _ : {} = println_nat (fold (fun a x { a +ₙ x }) 0 (rev_app (nats 6) []))
val rec to_u64 : nat ⇒ uint64 = fun n { case n { Zero → 0u64 | S[p] → 1u64 + to_u64 p } }
val _ : {} = show_u64 (fold horner 1u64 (map2 to_u64 (nats 6)))
val _ : {} = println_nat (fold (fun a x { a +ₙ x }) 0
               (map2 (fun x { if x % 2u64 =? 0u64 { 3 } else { 4 } }) (ints 5 6u64)))

// Constructors, with and without argument.
type opt⟨a⟩ = [None ; Some of a]
val get : ∀a, a ⇒ opt⟨a⟩ ⇒ a = fun d o { case o { None → d | Some[x] → x } }
val some : ∀a, a ⇒ opt⟨a⟩ = fun x { Some[x] }
val _ : {} = show_u64 (get 1u64 (some 6u64 : opt⟨uint64⟩) + get 2u64 None)
val _ : {} = println_nat (get 1 (some 3 : opt⟨nat⟩) +ₙ get 2 None)

// Records and closures with several fields of each sort, and more fields than the mask.
type r⟨a,b⟩ = {x : a; n : nat; y : b; i : uint64; z : a}
val mk : ∀a b, a ⇒ b ⇒ r⟨a,b⟩ = fun a b { {x = a, n = 2, y = b, i = 9u64, z = a} }
val swap : ∀a b, r⟨a,b⟩ ⇒ r⟨b,a⟩ =
  fun r { {x = r.y, n = S[r.n], y = r.x, i = r.i + 1u64, z = r.y} }
val _ : {} = let r = swap (mk 5u64 4); show_u64 (r.y + r.i); println_nat (r.x +ₙ r.n +ₙ r.z)
val _ : {} = let r = swap (mk 3 8u64); show_u64 (r.x + r.i + r.z); println_nat (r.y)
val many : ∀a, a ⇒ a ⇒ (a ⇒ a ⇒ a) ⇒ a = fun a b f {
  let c = f a b; let d = f b c; let e = f c d; let g = f d e; let h = f e g;
  let i = f g h; let j = f h i; let k = f i j; let l = f j k;
  let r = {a = a, b = b, c = c, d = d, e = e, g = g, h = h, i = i, j = j, k = k, l = l};
  let c = fun u { f (f (f r.a b) (f c d)) (f (f e g) (f (f h i) (f (f j k) (f l r.l)))) };
  let s = f (f r.b r.c) (f (f r.d r.e) (f (f r.g r.h) (f (f r.i r.j) r.k)));
  f (c {}) s
}
val _ : {} = show_u64 (many 1u64 2u64 (fun x y { x + y }))
val _ : {} = println_nat (many 1 0 (fun x y { case x { Zero → y | S[_] → case y { Zero → 2 | S[p] → p } } }))

// Lazy values and continuations.
val delay : ∀a, a ⇒ lazy⟨a⟩ = fun x { lazy { print "."; x } }
val run : ∀a, (lazy⟨a⟩) → a = fun l { force l }
val _ : {} = show_u64 (delim { run (delay 12u64) + 1u64 })
val _ : {} = println_nat (delim { run (delay 3) })
val jump : ∀a, bool ⇒ a ⇒ a ⇒ a = fun b x y {
  delim { save k { if b { restore k x } else { y } } } }
val _ : {} = show_u64 (jump true 3u64 3u64 + jump false 32u64 32u64)
val _ : {} = println_nat (jump true 1 1 +ₙ jump false 2 2)
