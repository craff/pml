include lib.bool
include lib.nat
include lib.nat_proofs
include lib.either
include lib.list
include tests.ramsey

type bot = ∀x,x
type part = nat ⇒ bool

def full : ι = fun y { true }
def comp⟨a:ι⟩ : ι = fun y { not (a y) }
def cap⟨a:ι,b:ι⟩ : ι = fun y { if a y { b y } else { false } }

// To decide [a], we can use that we already know [u⟨b⟩].
type filter⟨u:ι→ο⟩ =
  { all : u⟨full⟩
  ; dec : ∀a b:ι, a∈part → b∈part → u⟨b⟩ → either⟨u⟨a⟩, u⟨comp⟨a⟩⟩⟩
  ; cap : ∀a b:ι, a∈part → b∈part → u⟨a⟩ → u⟨b⟩ → u⟨cap⟨a,b⟩⟩
  ; inf : ∀a:ι, a∈part → u⟨a⟩ → ∀m:ι, m∈nat → ∃y∈nat, {} | m ≤ y && a y }

val same : bool ⇒ bool ⇒ bool = fun c b { if c { b } else { not b } }

// All the elements of [l] are smaller than [z], and have the color [c] with it.
val rec all : (nat ⇒ nat ⇒ bool) ⇒ bool ⇒ list⟨nat⟩ ⇒ nat ⇒ bool = fun f c l z {
  case l {
    []   → true
    x::l → if lt x z { if same c (f x z) { all f c l z } else { false } } else { false }
  }
}
val rec homog : (nat ⇒ nat ⇒ bool) ⇒ bool ⇒ list⟨nat⟩ ⇒ bool = fun f c l {
  case l { [] → true | x::l → if all f c l x { homog f c l } else { false } }
}

def none⟨f,c,n⟩ = (∃l∈list⟨nat⟩, {} | eq (length l) n && homog f c l) → bot
def compat⟨f,c,l,a,m⟩ =
  ∀z∈nat, a z ≡ true ⇒ m ≤ z ⇒ all f c l z ≡ true

val rec leq_succ_lt : ∀y z∈nat, S[y] ≤ z ⇒ y < z = fun y z h {
  case z { 0 → ✂ | S[z] → case y { 0 → qed | S[y] → leq_succ_lt y z {} } }
}
val rec lt_to_leq : ∀y z∈nat, y < z ⇒ y ≤ z = fun y z h {
  case z { 0 → case y { 0 → ✂ | S[_] → ✂ }
           S[z] → case y { 0 → qed | S[y] → lt_to_leq y z {} } }
}
val rec leq_succ : ∀y∈nat, y ≤ S[y] = fun y { case y { 0 → qed | S[y] → leq_succ y } }

// The compatible numbers after [y], if [y] is added to the list.
val add_same : ∀f∈(nat ⇒ nat ⇒ bool), ∀c∈bool, ∀l∈list⟨nat⟩, ∀a b∈part, ∀m y∈nat,
    compat⟨f, c, l, a, m⟩ → m ≤ y ≡ true
    → (∀z∈nat, b z ≡ true ⇒ a z && same c (f y z))
    → compat⟨f, c, y::l, b, S[y]⟩ =
  fun f c l a b m y p h q z hz hm {
    use leq_succ_lt y z hm;
    use leq_trans m y S[y] h (leq_succ y);
    use leq_trans m S[y] z {} hm;
    use q z hz;
    use p z {} {};
    qed
  }
val add_other : ∀f∈(nat ⇒ nat ⇒ bool), ∀c∈bool, ∀l∈list⟨nat⟩, ∀a b∈part, ∀m y∈nat,
    compat⟨f, c, l, a, m⟩ → m ≤ y ≡ true
    → (∀z∈nat, b z ≡ true ⇒ a z ≡ true)
    → compat⟨f, c, l, b, S[y]⟩ =
  fun f c l a b m y p h q z hz hm {
    use leq_trans m y S[y] h (leq_succ y);
    use leq_trans m S[y] z {} hm;
    use q z hz;
    p z {} {}
  }

// The ultrafilter chooses a color for each number. We search [y] in the set [a] of the
// numbers that are compatible with the ones that we already have.
val rec search : ∀f∈(nat ⇒ nat ⇒ bool), ∀u:ι→ο, filter⟨u⟩ → ∀n1 n2:ι, ∀o1 o2,
    ∀k1∈nat^o1, ∀k2∈nat^o2, ∀l1 l2∈list⟨nat⟩, ∀a:ι, a∈part → u⟨a⟩ → ∀m∈nat,
      compat⟨f, true, l1, a, m⟩ → compat⟨f, false, l2, a, m⟩
      → homog f true l1 ≡ true → homog f false l2 ≡ true
      → k1 + length l1 ≡ n1 → k2 + length l2 ≡ n2
      → none⟨f, true, n1⟩ → none⟨f, false, n2⟩ → bot =
  fun f u k1 k2 l1 l2 a ua m p1 p2 h1 h2 e1 e2 x1 x2 {
    case k1 {
      0     → use compare_refl (length l1); x1 (l1, {})
      S[k1] →
        case k2 {
          0     → use compare_refl (length l2); x2 (l2, {})
          S[k2] →
            let y : ∃y∈nat, {} | m ≤ y && a y = u.inf a ua m;
            let (y, q) = y;
            deduce m ≤ y && a y;
            use p1 y {} {};
            use p2 y {} {};
            let c : part = f y;
            use add_n_succ k1 (length l1);
            use add_n_succ k2 (length l2);
            case u.dec c a ua {
              InL[uc] →
                let b : part = fun z { if a z { c z } else { false } };
                let q1 : compat⟨f, true, y::l1, b, S[y]⟩ =
                  add_same f true l1 a b m y p1 {} (fun z h { if a z { qed } else { ✂ } });
                let q2 : compat⟨f, false, l2, b, S[y]⟩ =
                  add_other f false l2 a b m y p2 {} (fun z h { if a z { qed } else { ✂ } });
                search f u k1 S[k2] (y::l1) l2 b (u.cap a c ua uc) S[y]
                  q1 q2 {} {} {} {} x1 x2
              InR[uc] →
                let c' : part = fun z { not (c z) };
                let b : part = fun z { if a z { c' z } else { false } };
                let q1 : compat⟨f, true, l1, b, S[y]⟩ =
                  add_other f true l1 a b m y p1 {} (fun z h { if a z { qed } else { ✂ } });
                let q2 : compat⟨f, false, y::l2, b, S[y]⟩ =
                  add_same f false l2 a b m y p2 {} (fun z h {
                    if a z { if c z { ✂ } else { qed } } else { ✂ } });
                search f u S[k1] k2 l1 (y::l2) b (u.cap a c' ua uc) S[y]
                  q1 q2 {} {} {} {} x1 x2
            }
        }
    }
  }

// As many numbers as we want, and all the pairs have the same color.
type clique⟨f,c⟩ =
  ∀n:ι, n∈nat → ∃l∈list⟨nat⟩, {} | eq (length l) n && homog f c l

val ramsey_filter : ∀f∈(nat ⇒ nat ⇒ bool), ∀u:ι→ο, filter⟨u⟩ →
                      either⟨clique⟨f,true⟩, clique⟨f,false⟩⟩ =
  fun f u {
    save r {
      InL[fun n1 { save s1 { restore r InR[fun n2 { save s2 {
        search f u n1 n2 [] [] full u.all 0 (fun z h i { qed }) (fun z h i { qed }) {} {}
          (add_n_zero n1) (add_n_zero n2)
          (fun l { restore s1 l }) (fun l { restore s2 l })
      }}]}}]
    }
  }

def ok⟨c,a,y:ι⟩ = (c ≡ true → a y ≡ true) × (c ≡ false → a y ≡ true → bot)
def inter⟨b,n,y:ι⟩ = ∀i:ι, i∈nat → i < n → ok⟨b i, ψ⟨i⟩, y⟩
def inf⟨b,i:ι⟩ = ∀m:ι, m∈nat → ∃y∈nat, inter⟨b,i,y⟩ × m ≤ y × ψ⟨i⟩ y ≡ true
def good⟨b,n⟩ =
  ∀i:ι, i∈nat → i < n → (b i ≡ true → inf⟨b,i⟩) × (b i ≡ false → inf⟨b,i⟩ → bot)
def agree⟨b1,b2,n⟩ = ∀i:ι, i∈nat → i < n → b1 i ≡ b2 i

val rec lt_succ : ∀n∈nat, n < S[n] = fun n { case n { 0 → qed | S[n] → lt_succ n } }
val rec lt_lt_succ : ∀j i k∈nat, j < i ⇒ i < S[k] ⇒ j < k = fun j i k h1 h2 {
  case i { 0 → case j { 0 → ✂ | S[_] → ✂ } | S[i] →
    case k { 0 → case i { 0 → ✂ | S[_] → ✂ } | S[k] →
      case j { 0 → qed | S[j] → lt_lt_succ j i k {} {} } } }
}

val inter_ext : ∀b1 b2∈part, ∀n∈nat, ∀y:ι, agree⟨b1,b2,n⟩ → inter⟨b1,n,y⟩ → inter⟨b2,n,y⟩ =
  fun b1 b2 n h p i hi {
    let _ : b1 i ≡ b2 i = h i hi;
    p i hi
  }
val inf_ext : ∀b1 b2∈part, ∀n∈nat, agree⟨b1,b2,n⟩ → inf⟨b1,n⟩ → inf⟨b2,n⟩ =
  fun b1 b2 n h p m {
    let (y, q) = p m;
    (y, (inter_ext b1 b2 n h q.1, q.2, q.3))
  }

val good_ext : ∀b1 b2∈part, ∀n∈nat, agree⟨b1,b2,n⟩ → good⟨b1,n⟩ → good⟨b2,n⟩ =
  fun b1 b2 n h g i hi {
    let _ : b1 i ≡ b2 i = h i hi;
    let hh : agree⟨b1,b2,i⟩ = fun j hj { use lt_trans j i n hj hi; h j {} };
    let hs : agree⟨b2,b1,i⟩ = fun j hj { let _ : b1 j ≡ b2 j = hh j hj; qed };
    let p = g i hi;
    (fun e { inf_ext b1 b2 i hh (p.1 e) }, fun e k { p.2 e (inf_ext b2 b1 i hs k) })
  }

// Two good choices are the same.
val rec unique : ∀b1 b2∈part, ∀n1 n2∈nat, good⟨b1,n1⟩ → good⟨b2,n2⟩ →
                   ∀k∈nat, ∀i∈nat, i < k → i < n1 → i < n2 → b1 i ≡ b2 i =
  fun b1 b2 n1 n2 g1 g2 k i h h1 h2 {
    case k { 0 → case i { 0 → ✂ | S[_] → ✂ } | S[k] →
    let hh : agree⟨b1,b2,i⟩ = fun j hj {
      use lt_lt_succ j i k hj h;
      use lt_trans j i n1 hj h1;
      use lt_trans j i n2 hj h2;
      unique b1 b2 n1 n2 g1 g2 k j {} {} {}
    };
    let hs : agree⟨b2,b1,i⟩ = fun j hj { let _ : b1 j ≡ b2 j = hh j hj; qed };
    let p1 = g1 i h1;
    let p2 = g2 i h2;
    if b1 i {
      if b2 i { qed } else { p2.2 {} (inf_ext b1 b2 i hh (p1.1 {})) }
    } else {
      if b2 i { p1.2 {} (inf_ext b2 b1 i hs (p2.1 {})) } else { qed }
    }}
  }

val leq_max_l : ∀m n∈nat, m ≤ max m n = fun m n {
  use leq_refl m; use compare_sym m n;
  case compare m n { Ls → qed | Eq → qed | Gr → qed }
}
val leq_max_r : ∀m n∈nat, n ≤ max m n = fun m n {
  use leq_refl n; use compare_sym m n;
  case compare m n { Ls → qed | Eq → qed | Gr → qed }
}

// The number [i] is smaller than [n], or equal.
val split : ∀i n∈nat, i < S[n] ⇒ either⟨i < n, i ≡ n⟩ = fun i n h {
  case compare i n { Ls → InL[{}] | Eq → use compare_eq i n {}; InR[{}]
  | Gr → use compare_sym n i; use lt_lt_succ n i n {} h; use compare_refl n; ✂ }
}

def many⟨b,n⟩ = ∀m:ι, m∈nat → ∃y∈nat, inter⟨b,n,y⟩ × m ≤ y

val many_yes : ∀b∈part, ∀n∈nat, b n ≡ true ⇒ inf⟨b,n⟩ → many⟨b,S[n]⟩ = fun b n e p m {
  let (y, q) = p m;
  (y, (fun i hi {
         case split i n hi {
           InL[_] → q.1 i {}
           InR[_] → (fun _ { qed }, fun e { ✂ })
         }
       }, q.2))
}
val last : ∀b∈part, ∀n∈nat, ∀y:ι, b n ≡ false ⇒ inter⟨b,n,y⟩ → (ψ⟨n⟩ y ≡ true → bot) → inter⟨b,S[n],y⟩ =
  fun b n e q no i hi {
    case split i n hi {
      InL[_] → q i {}
      InR[_] → (fun e { ✂ }, fun _ e { no {} })
    }
  }

// We change the choice of the part [n] only if a number of this part is used.
val many_no : ∀b∈part, ∀n∈nat, b n ≡ false ⇒ (inf⟨b,n⟩ → bot) → many⟨b,n⟩ → many⟨b,S[n]⟩ =
  fun b n e p r m {
    save k {
      let (y, q) = r m;
      let q1 : inter⟨b,n,y⟩ = q.1;
      let no : ψ⟨n⟩ y ≡ true → bot = fun _ {
        p (fun m' {
          let (z, q) = r (max m m');
          let q1 : inter⟨b,n,z⟩ = q.1;
          use leq_max_l m m';
          use leq_max_r m m';
          use leq_trans m (max m m') z {} q.2;
          use leq_trans m' (max m m') z {} q.2;
          save k2 { restore k (z, (last b n {} q1 (fun _ { restore k2 (z, (q1, {}, {})) }), {})) }
        })
      };
      (y, (last b n {} q1 no, q.2))
    }
  }

// There are as many numbers as we want in the intersection of the chosen parts.
val rec good_many : ∀o, ∀b∈part, ∀n∈nat^o, good⟨b,n⟩ → many⟨b,n⟩ = fun b n g {
  case n {
    0    → fun m { (m, (fun i hi { case i { 0 → ✂ | S[_] → ✂ } }, leq_refl m)) }
    S[n] →
      use lt_succ n;
      let p = g n {};
      if b n { many_yes b n {} (p.1 {}) } else {
        let g' : good⟨b,n⟩ = fun i hi { use lt_trans i n S[n] hi {}; g i {} };
        many_no b n {} (p.2 {}) (good_many b n g')
      }
  }
}

val lt_neq : ∀i n∈nat, i < n ⇒ eq i n ≡ false = fun i n h {
  case compare i n { Ls → qed | Eq → ✂ | Gr → ✂ }
}

// The choice [c] for the part [n], added to the choices [b].
def put⟨b:ι,n:ι,c:ι⟩ : ι = fun i { if eq i n { c } else { b i } }

val good_put : ∀b∈part, ∀n∈nat, ∀c∈bool, good⟨b,n⟩ →
                 (c ≡ true → inf⟨b,n⟩) → (c ≡ false → inf⟨b,n⟩ → bot) → good⟨put⟨b,n,c⟩,S[n]⟩ =
  fun b n c g p1 p2 {
    let b' : part = fun i { if eq i n { c } else { b i } };
    let ag : agree⟨b,b',n⟩ = fun i hi { use lt_neq i n hi; qed };
    let ag' : agree⟨b',b,n⟩ = fun i hi { use lt_neq i n hi; qed };
    use compare_refl n;
    fun i hi {
      case split i n hi {
        InL[_] → good_ext b b' n ag g i {}
        InR[_] → (fun _ { inf_ext b b' n ag (p1 {}) }, fun _ h { p2 {} (inf_ext b' b n ag' h) })
      }
    }
  }

val lt_leq : ∀i n m∈nat, i < n ⇒ n ≤ m ⇒ i < m = fun i n m h1 h2 {
  case compare n m { Ls → use lt_trans i n m h1 {}; qed | Eq → use compare_eq n m {}; qed
                   | Gr → ✂ }
}

// We keep the choices [b0], and then we take a part if we can, and its complement otherwise.
val rec extend : ∀o, ∀b0∈part, ∀n0∈nat, good⟨b0,n0⟩ → ∀n:ι, n∈nat^o → ∃b∈part, good⟨b,n⟩ =
  fun b0 n0 g0 n {
    if leq n n0 { (b0, fun i hi { use lt_leq i n n0 hi {}; g0 i {} }) } else {
      case n {
        0    → use zero_leq n0; ✂
        S[n] →
          let (b, g) = extend b0 n0 g0 n;
          save k {
            (put⟨b,n,false⟩, good_put b n false g (fun e { ✂ }) (fun _ h {
              restore k (put⟨b,n,true⟩, good_put b n true g (fun _ { h }) (fun e { ✂ }))
            }))
          }
      }
    }
  }

// If we make more choices, the intersection is smaller.
val inter_sub : ∀b1 b2∈part, ∀n1 n2∈nat, good⟨b1,n1⟩ → good⟨b2,n2⟩ → n1 ≤ n2 →
                  ∀y:ι, inter⟨b2,n2,y⟩ → inter⟨b1,n1,y⟩ =
  fun b1 b2 n1 n2 g1 g2 h q i hi {
    use lt_leq i n1 n2 hi h;
    use lt_succ i;
    let _ : b1 i ≡ b2 i = unique b1 b2 n1 n2 g1 g2 S[i] i {} {} {};
    q i {}
  }

// The parts that contain the intersection of the parts chosen before some number.
def large⟨a:ι⟩ = ∃n:ι, ∃b:ι,
  { num : n∈nat ; b : b∈part ; good : good⟨b,n⟩
  ; sub : ∀y:ι, y∈nat → inter⟨b,n,y⟩ → a y ≡ true }

val all : large⟨full⟩ =
  {num = 0, b = full, good = fun i hi { case i { 0 → ✂ | S[_] → ✂ } }, sub = fun y q { qed }}

val dec : ∀a b:ι, a∈part → b∈part → large⟨b⟩ → either⟨large⟨a⟩, large⟨comp⟨a⟩⟩⟩ = fun a b0 v {
  let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ a = χ a;
  let (b, g) = extend v.b v.num v.good S[n];
  use lt_succ n;
  if b n {
    InL[{num = S[n], b = b, good = g, sub = fun y q { (q n {}).1 {} }}]
  } else {
    InR[{num = S[n], b = b, good = g, sub = fun y q {
      if a y { (q n {}).2 {} {} } else { qed }
    }}]
  }
}

// If an element is refused by both parts, we change the most recent choice.
val meet : ∀a b:ι, a∈part → b∈part → large⟨a⟩ → large⟨b⟩ → large⟨cap⟨a,b⟩⟩ = fun a b v w {
  let n1 = v.num; let b1 = v.b;
  let n2 = w.num; let b2 = w.b;
  if leq n1 n2 {
    {num = n2, b = b2, good = w.good, sub = fun y q {
      let _ = w.sub y q;
      let _ = v.sub y (inter_sub b1 b2 n1 n2 v.good w.good {} q);
      qed
    }}
  } else {
    use leq_total n1 n2;
    {num = n1, b = b1, good = v.good, sub = fun y q {
      let _ = w.sub y (inter_sub b2 b1 n2 n1 w.good v.good {} q);
      let _ = v.sub y q;
      qed
    }}
  }
}

val infinite : ∀a:ι, a∈part → large⟨a⟩ → ∀m:ι, m∈nat → ∃y∈nat, {} | m ≤ y && a y = fun a v m {
  let (y, q) = good_many v.b v.num v.good m;
  let _ = v.sub y q.1;
  let _ = q.2;
  (y, {})
}

val ultrafilter : filter⟨large⟩ = {all = all, dec = dec, cap = meet, inf = infinite}

val ramsey_ac : ∀f:ι, f∈(nat ⇒ nat ⇒ bool) → either⟨clique⟨f,true⟩, clique⟨f,false⟩⟩ =
  fun f { ramsey_filter f ultrafilter }

// A clique with [n] elements and its color, from the ultrafilter.
val find : (nat ⇒ nat ⇒ bool) ⇒ nat ⇒ bool × list⟨nat⟩ = fun f n {
  delim {
    case ramsey_ac f {
      InL[h] → let (l, q) = h n; (true, l)
      InR[h] → let (l, q) = h n; (false, l)
    }
  }
}

// The same thing from the theorem on streams, which gives the smallest number first.
val rec ints : nat ⇒ stream⟨nat⟩ = fun n { fun _ { {hd = n, tl = ints S[n]} } }
val rec prefix : ∀a, nat ⇒ stream⟨a⟩ → list⟨a⟩ = fun n s {
  case n { 0 → [] | S[n] → let c = s {}; c.hd :: prefix n c.tl }
}
val find_stream : (nat ⇒ nat ⇒ bool) ⇒ nat ⇒ bool × list⟨nat⟩ = fun f n {
  delim {
    case ramsey2 f (ints 0) {
      InL[s] → (true, rev (prefix n s))
      InR[s] → (false, rev (prefix n s))
    }
  }
}

val rec print_nats : list⟨nat⟩ ⇒ {} = fun l {
  case l { [] → {} | x::l → print_nat x; print " "; print_nats l }
}
val print_clique : (nat ⇒ nat ⇒ bool) ⇒ bool × list⟨nat⟩ ⇒ {} = fun f r {
  if r.1 { print "true " } else { print "false " };
  print_nats r.2;
  if homog f r.1 r.2 { print "ok\n" } else { print "error\n" }
}
val compare_both : (nat ⇒ nat ⇒ bool) ⇒ nat ⇒ {} = fun f n {
  print_clique f (find_stream f n);
  print_clique f (find f n)
}

val rec is_even : nat ⇒ bool = fun n { case n { 0 → true | S[n] → not (is_even n) } }
val rec mod3 : nat ⇒ nat = fun n {
  case n { 0 → 0 | S[n] → case n { 0 → 1 | S[n] → case n { 0 → 2 | S[n] → mod3 n } } }
}

val main : {} =
  compare_both (fun x y { true }) 4;
  compare_both (fun x y { false }) 4;
  compare_both (fun x y { is_even (x + y) }) 4;
  compare_both (fun x y { eq (mod3 (x + y)) 0 }) 4
