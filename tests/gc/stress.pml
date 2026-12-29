// Random test of the garbage collector: see stress.sh, which changes the seed.
// Each value contains a hash computed from the ones of its children: a block that is
// freed too early, or not updated, gives a wrong hash.
include lib.nat
include lib.bool
include lib.list
include lib.either

type digit = [ D0 ; D1 ; D2 ; D3 ; D4 ; D5 ; D6 ; D7 ]

val next : digit ⇒ digit = fun d {
  case d {
    D0 → D1 | D1 → D2 | D2 → D3 | D3 → D4 | D4 → D5 | D5 → D6 | D6 → D7 | D7 → D0
  }
}
val next4 : digit ⇒ digit = fun d { next (next (next (next d))) }
val plus : digit ⇒ digit ⇒ digit = fun d e {
  case e {
    D0 → d | D1 → next d | D2 → next (next d) | D3 → next (next (next d))
    D4 → next4 d | D5 → next (next4 d) | D6 → next (next (next4 d))
    D7 → next (next (next (next4 d)))
  }
}
val mix : digit ⇒ digit ⇒ digit = fun d e {
  let d = case d {
    D0 → D3 | D1 → D6 | D2 → D0 | D3 → D5 | D4 → D7 | D5 → D1 | D6 → D4 | D7 → D2
  };
  plus d e
}
val opp : digit ⇒ digit = fun d {
  case d {
    D0 → D0 | D1 → D7 | D2 → D6 | D3 → D5 | D4 → D4 | D5 → D3 | D6 → D2 | D7 → D1
  }
}
val same : digit ⇒ digit ⇒ bool = fun d e {
  case plus d (opp e) {
    D0 → true | D1 → false | D2 → false | D3 → false
    D4 → false | D5 → false | D6 → false | D7 → false
  }
}

val code : digit ⇒ nat = fun d {
  case d { D0 → 0 | D1 → 1 | D2 → 2 | D3 → 3 | D4 → 4 | D5 → 5 | D6 → 6 | D7 → 7 }
}

type rec value = [
  Leaf ;
  N1 of { h : digit ; a : value } ;
  N3 of { h : digit ; a : value ; b : value ; c : value } ;
  Box of { h : digit ; z : lazy⟨value⟩ }
]
val hash : value ⇒ digit = fun v {
  case v { Leaf → D1 | N1[c] → c.h | N3[c] → c.h | Box[c] → c.h }
}
val n1 : value ⇒ value = fun a { N1[{ h = mix D1 (hash a), a = a }] }
val n3 : value ⇒ value ⇒ value ⇒ value = fun a b c {
  N3[{ h = mix (mix (hash a) (hash b)) (hash c), a = a, b = b, c = c }]
}

// It reads the value down to some depth.
val rec verify : nat ⇒ value ⇒ {} = fun n v {
  case n {
    0    → {}
    S[n] →
      let test : digit ⇒ {} = fun h { if same h (hash v) { {} } else { print "wrong\n" } };
      case v {
        Leaf   → {}
        N1[c]  → test (mix D1 (hash c.a)); verify n c.a
        N3[c]  →
          test (mix (mix (hash c.a) (hash c.b)) (hash c.c));
          verify n c.a; verify n c.b; verify n c.c
        Box[c] → let r = force c.z; test (hash r); verify n r
      }
  }
}

// Pseudo-random digits. The last ones are the oldest.
type key = { a : digit ; b : digit ; c : digit ; d : digit ; e : digit ; f : digit }
val turn : key ⇒ key = fun k {
  let a = mix k.f (mix k.e k.a);
  let b = mix k.e (mix k.d a);
  let c = mix k.d (mix k.c b);
  let d = mix k.c (mix k.b c);
  let e = mix k.b (mix k.a d);
  { a = a, b = b, c = c, d = d, e = e, f = k.a }
}
// Another sequence.
val other : key ⇒ key = fun k {
  turn { a = next k.b, b = k.a, c = k.d, d = next k.c, e = k.f, f = k.e }
}

type roots = { a : value ; b : value ; c : value ; d : value
             ; e : value ; f : value ; g : value ; i : value }
val get : digit ⇒ roots ⇒ value = fun d r {
  case d {
    D0 → r.a | D1 → r.b | D2 → r.c | D3 → r.d | D4 → r.e | D5 → r.f | D6 → r.g | D7 → r.i
  }
}
val update : digit ⇒ value ⇒ roots ⇒ roots = fun n v r {
  case n {
    D0 → { a = v, b = r.b, c = r.c, d = r.d, e = r.e, f = r.f, g = r.g, i = r.i }
    D1 → { a = r.a, b = v, c = r.c, d = r.d, e = r.e, f = r.f, g = r.g, i = r.i }
    D2 → { a = r.a, b = r.b, c = v, d = r.d, e = r.e, f = r.f, g = r.g, i = r.i }
    D3 → { a = r.a, b = r.b, c = r.c, d = v, e = r.e, f = r.f, g = r.g, i = r.i }
    D4 → { a = r.a, b = r.b, c = r.c, d = r.d, e = v, f = r.f, g = r.g, i = r.i }
    D5 → { a = r.a, b = r.b, c = r.c, d = r.d, e = r.e, f = v, g = r.g, i = r.i }
    D6 → { a = r.a, b = r.b, c = r.c, d = r.d, e = r.e, f = r.f, g = v, i = r.i }
    D7 → { a = r.a, b = r.b, c = r.c, d = r.d, e = r.e, f = r.f, g = r.g, i = v }
  }
}
val child : digit ⇒ value ⇒ value = fun d v {
  case v {
    Leaf   → v
    N1[c]  → c.a
    N3[c]  → if same d D0 { c.a } else { if same d D1 { c.b } else { c.c } }
    Box[c] → force c.z
  }
}

// Boxes: their value is computed later, maybe by several threads, which share it.
val lazy_box : value ⇒ value = fun v {
  Box[{ h = mix D1 (mix D1 (hash v)), z = lazy { n1 (n1 v) } }]
}
val task_box : value ⇒ value ⇒ value = fun v w {
  Box[{ h = mix D1 (mix D1 (hash v))
      , z = parallel { let r = n1 v; verify 3 w; verify 3 v; n1 r } }]
}

// More arguments than registers, and tail calls that change their number.
val many : value ⇒ value ⇒ value ⇒ value ⇒ value ⇒ value ⇒ value ⇒ value ⇒ value ⇒ value =
  fun a b c d e f g h i { n3 (n3 a b c) (n3 d e f) (n3 g h i) }
val rec rotate : nat ⇒ value ⇒ value ⇒ value ⇒ value ⇒ value ⇒ value ⇒ value ⇒ value =
  fun n a b c d e f g {
    case n { 0 → many a b c d e f g a b | S[n] → rotate n (n1 b) c d e f g a }
  }

// The continuation is used after the allocation of other values, and [v] and [w] are
// only in the copy of the stack.
val jump : (value ⇒ value) ⇒ value ⇒ value ⇒ value = fun work v w {
  delim {
    let f : either⟨value → value, value⟩ = save k { InL[fun x { restore k InR[x] }] };
    case f {
      InL[g] → g (work (n1 v))
      InR[x] → let y = work w; verify 2 x; n3 x y v
    }
  }
}

val rec run : nat ⇒ nat ⇒ key ⇒ roots ⇒ roots = fun depth steps k r {
  case steps {
    0        → r
    S[steps] →
      let k = turn k;
      let x = get k.b r;
      let y = get k.c r;
      let z = get k.d r;
      let put : value ⇒ roots = fun v { run depth steps k (update k.e v r) };
      case k.a {
        D0 → put (n3 x y z)
        D1 → put (n3 x y (n1 z))
        D2 → put (child k.c x)
        D3 → put (lazy_box x)
        D4 → put (task_box x y)
        D5 → verify 4 x; put (rotate 3 x y z x y z r.a)
        D6 →
          case depth {
            0        → put (child D0 x)
            S[depth] →
              // a task, and the same values are used before its result
              let d = k.c;
              let l = other k;
              let t = parallel { get d (run depth 12 l r) };
              let v = get d (run depth 6 (other l) r);
              let u = force t;
              verify 3 u; verify 3 v; verify 3 x;
              put (n3 u v x)
          }
        D7 →
          case depth {
            0        → put (n1 x)
            S[depth] →
              let work : value ⇒ value = fun v {
                get k.d (run depth 6 (other k) (update D2 v r))
              };
              let v = jump work x y;
              verify 3 v; verify 3 z;
              put v
          }
      }
  }
}

val rec loop : nat ⇒ key ⇒ roots ⇒ {} = fun n k r {
  case n {
    0    → {}
    S[n] →
      let r = run 3 20 k r;
      verify 3 r.a; verify 3 r.i;
      println_nat (code (mix (mix (hash r.a) (hash r.d)) (hash r.i)));
      loop n (other k) r
  }
}

val seed : key = { a = D1, b = D2, c = D3, d = D4, e = D5, f = D6 }
val main : {} =
  delim {
    let v = Leaf;
    loop 3 seed { a = v, b = v, c = v, d = v, e = v, f = v, g = v, i = v }
  }
