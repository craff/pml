// Recursive calls under a constructor: they are compiled as loops.
include lib.nat
include lib.bool
include lib.list
include lib.either
include lib.uint64
include tests.compute.print

val rec upto : nat ⇒ nat ⇒ list⟨nat⟩ = fun n x {
  case n { Zero → [] | S[n] → x :: upto n S[x] }
}
val rec append : ∀a, list⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ = fun l m {
  case l { [] → m | x::l → x :: append l m }
}
// calls that are already tail calls, and unknown functions
val rec keep : ∀a, (a ⇒ bool) ⇒ list⟨a⟩ ⇒ list⟨a⟩ = fun f l {
  case l { [] → [] | x::l → if f x { x :: keep f l } else { keep f l } }
}
// several blocks for each call
val rec stutter : ∀a, list⟨a⟩ ⇒ list⟨a⟩ = fun l {
  case l { [] → [] | x::l → x :: x :: stutter l }
}
val rec even : nat ⇒ bool = fun n { case n { 0 → true | S[p] → not (even p) } }

val test_lists : {} ⇒ {} = fun u {
  print_l (append (upto 3 0) (upto 2 7));
  print_l (keep even (upto 9 0));
  print_l (stutter (keep even (append (upto 4 0) (upto 4 0))))
}
val t1 : {} = test_lists {}

// The end of a list only: the numbers are not in blocks.
val rec numbers : nat ⇒ uint64 ⇒ list⟨uint64⟩ = fun n x {
  case n { Zero → [] | S[n] → x :: numbers n ((x * 1103u64 + 12345u64) % 65521u64) }
}
val rec sum : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun l acc {
  case l { [] → acc | x::l → sum l ((acc * 31u64 + x) % 65521u64) }
}
val rec add_all : uint64 ⇒ list⟨uint64⟩ ⇒ list⟨uint64⟩ = fun d l {
  case l { [] → [] | x::l → (x + d) :: add_all d l }
}
val print_sum : list⟨uint64⟩ ⇒ {} = fun l { println_nat (to_nat (sum l 0u64 % 50u64)) }

// Several positions for the field that is filled, and two functions.
type rec tree = [ Leaf ; Left of { sub : tree ; x : nat } ; Right of { x : nat ; y : nat ; sub : tree }
                ; Node of { l : tree ; r : tree } ]
val rec zigzag : nat ⇒ tree = fun n {
  case n {
    Zero → Leaf
    S[p] → case p {
      Zero → Left[{ sub = Leaf, x = 1 }]
      S[q] → Left[{ sub = Right[{ x = 0, y = 1, sub = zigzag q }], x = 2 }]
    }
  }
}
val rec mirror : tree ⇒ tree = fun t {
  case t {
    Leaf     → Leaf
    Left[c]  → let x = c.x; Right[{ x = x, y = 2, sub = mirror c.sub }]
    Right[c] → let x = c.y; Left[{ sub = mirror c.sub, x = x }]
    Node[c]  → Node[{ l = mirror c.r, r = mirror c.l }]
  }
}
val rec print_tree : tree ⇒ {} = fun t {
  case t {
    Leaf     → print "."
    Left[c]  → print "L"; print_nat c.x; print_tree c.sub
    Right[c] → print "R"; print_nat c.x; print_nat c.y; print_tree c.sub
    Node[c]  → print "("; print_tree c.l; print ","; print_tree c.r; print ")"
  }
}
val test_trees : {} ⇒ {} = fun u {
  let t = zigzag 5;
  print_tree t; print "\n";
  print_tree (mirror t); print "\n";
  print_tree (mirror Node[{ l = Node[{ l = t, r = Leaf }], r = mirror (zigzag 3) }]); print "\n"
}
val t2 : {} = test_trees {}

// Two lists built in parallel
val both : nat ⇒ {} = fun n {
  let l = parallel { add_all 3u64 (numbers n 1u64) };
  let m = add_all 5u64 (numbers n 2u64);
  print_sum (append (force l) m)
}
val rec repeat : nat ⇒ nat ⇒ {} = fun k n {
  case k { Zero → {} | S[k] → both n; repeat k n }
}
val t3 : {} = repeat 5 2000

// The end of the list is computed twice, with a continuation: the first list must not change.
type rec chain = [ Cons of { hd : nat ; tl : chain } ; Stop of ({} → {}) → {} ; Old of {} → {} ]
val rec build : nat → chain = fun n {
  case n {
    S[p] → Cons[{ hd = n, tl = build p }]
    Zero →
      let r : either⟨({} → {}) → {}, {} → {}⟩ = save k { InL[fun x { restore k InR[x] }] };
      case r { InL[g] → Stop[g] | InR[f] → Old[f] }
  }
}
val rec describe : chain ⇒ {} = fun c {
  case c {
    Cons[c] → print_nat c.hd; print " "; describe c.tl
    Stop[_] → print "stop\n"
    Old[_]  → print "old\n"
  }
}
val rec again : chain ⇒ chain → {} = fun c all {
  case c {
    Cons[c] → again c.tl all
    Stop[g] → g (fun u { describe all })
    Old[f]  → describe all; f {}
  }
}
val t4 : {} = delim { let c = build 3; again c c }
