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

def next⟨u:ι→ι→ο,a:ι,m:ι⟩ =
  ∃y:ι, {hd : y∈nat; le : m ≤ y; ok : a y ≡ true; tl : u⟨a,S[y]⟩}

// [u⟨a,m⟩] gives the numbers of [a] from [m], in increasing order. A new part is decided on
// the numbers that we already have.
type filter⟨u:ι→ι→ο⟩ =
  { all : u⟨full,0⟩
  ; dec : ∀a b m:ι, a∈part →? b∈part →? m∈nat →? u⟨b,m⟩
            →? either⟨u⟨cap⟨a,b⟩,m⟩, u⟨cap⟨comp⟨a⟩,b⟩,m⟩⟩
  ; cap : ∀a b m:ι, a∈part →? b∈part →? m∈nat →? u⟨a,m⟩ →? u⟨b,m⟩ →? u⟨cap⟨a,b⟩,m⟩
  ; next : ∀a m:ι, a∈part →? m∈nat →? u⟨a,m⟩
             →? next⟨u,a,m⟩ }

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

def none⟨f,c,n⟩ = (∃l∈list⟨nat⟩, {} | eq (length l) n && homog f c l) →? bot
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
    compat⟨f, c, l, a, m⟩ →? m ≤ y ≡ true
    →? (∀z∈nat, b z ≡ true ⇒ a z && same c (f y z))
    →? compat⟨f, c, y::l, b, S[y]⟩ =
  fun f c l a b m y p h q z hz hm {
    use leq_succ_lt y z hm;
    use leq_trans m y S[y] h (leq_succ y);
    use leq_trans m S[y] z {} hm;
    use q z hz;
    use p z {} {};
    qed
  }
val add_other : ∀f∈(nat ⇒ nat ⇒ bool), ∀c∈bool, ∀l∈list⟨nat⟩, ∀a b∈part, ∀m y∈nat,
    compat⟨f, c, l, a, m⟩ →? m ≤ y ≡ true
    →? (∀z∈nat, b z ≡ true ⇒ a z ≡ true)
    →? compat⟨f, c, l, b, S[y]⟩ =
  fun f c l a b m y p h q z hz hm {
    use leq_trans m y S[y] h (leq_succ y);
    use leq_trans m S[y] z {} hm;
    use q z hz;
    p z {} {}
  }

// The ultrafilter chooses a color for each number. We search [y] in the set [a] of the
// numbers that are compatible with the ones that we already have.
val rec search : ∀f∈(nat ⇒ nat ⇒ bool), ∀u:ι→ι→ο, filter⟨u⟩ →? ∀n1 n2:ι, ∀o1 o2,
    ∀k1∈nat^o1, ∀k2∈nat^o2, ∀l1 l2∈list⟨nat⟩, ∀a m:ι, a∈part →? m∈nat →? u⟨a,m⟩ →?
      compat⟨f, true, l1, a, m⟩ →? compat⟨f, false, l2, a, m⟩
      →? homog f true l1 ≡ true →? homog f false l2 ≡ true
      →? S[k1] + length l1 ≡ n1 →? S[k2] + length l2 ≡ n2
      →? none⟨f, true, n1⟩ →? none⟨f, false, n2⟩ →? bot =
  fun f u k1 k2 l1 l2 a m ua p1 p2 h1 h2 e1 e2 x1 x2 {
    let u0:ι→ι→ο such that u : filter⟨u0⟩;
    let r : next⟨u0,a,m⟩ = u.next a m ua;
    let y = r.hd;
    let _ = r.le;
    let _ = r.ok;
    use p1 y {} {};
    use p2 y {} {};
    case k1 {
      0     → use compare_refl (length l1); x1 (y::l1, {})
      S[k1] →
        case k2 {
          0     → use compare_refl (length l2); x2 (y::l2, {})
          S[k2] →
            let c : part = f y;
            use add_n_succ k1 (length l1);
            use add_n_succ k2 (length l2);
            case u.dec c a S[y] r.tl {
              InL[ub] →
                let b : part = fun z { if c z { a z } else { false } };
                let q1 : compat⟨f, true, y::l1, b, S[y]⟩ =
                  add_same f true l1 a b m y p1 {} (fun z h { if c z { qed } else { ✂ } });
                let q2 : compat⟨f, false, l2, b, S[y]⟩ =
                  add_other f false l2 a b m y p2 {} (fun z h { if c z { qed } else { ✂ } });
                search f u k1 S[k2] (y::l1) l2 b S[y] ub q1 q2 {} {} {} {} x1 x2
              InR[ub] →
                let c' : part = fun z { not (c z) };
                let b : part = fun z { if c' z { a z } else { false } };
                let q1 : compat⟨f, true, l1, b, S[y]⟩ =
                  add_other f true l1 a b m y p1 {} (fun z h { if c' z { qed } else { ✂ } });
                let q2 : compat⟨f, false, y::l2, b, S[y]⟩ =
                  add_same f false l2 a b m y p2 {} (fun z h { if c z { ✂ } else { qed } });
                search f u S[k1] k2 l1 (y::l2) b S[y] ub q1 q2 {} {} {} {} x1 x2
            }
        }
    }
  }

// As many numbers as we want, and all the pairs have the same color.
type clique⟨f,c⟩ =
  ∀n:ι, n∈nat →? ∃l∈list⟨nat⟩, {} | eq (length l) n && homog f c l

val ramsey_filter : ∀f∈(nat ⇒ nat ⇒ bool), ∀u:ι→ι→ο, filter⟨u⟩ →?
                      either⟨clique⟨f,true⟩, clique⟨f,false⟩⟩ =
  fun f u {
    save r {
      InL[fun n1 { case n1 { 0 → ([], {}) | S[k1] → save s1 {
        restore r InR[fun n2 { case n2 { 0 → ([], {}) | S[k2] → save s2 {
          search f u k1 k2 [] [] full 0 u.all (fun z h i { qed }) (fun z h i { qed }) {} {}
            (add_n_zero S[k1]) (add_n_zero S[k2])
            (fun l { restore s1 l }) (fun l { restore s2 l })
        }}}]}}}]
    }
  }

// Increasing streams of numbers from [m], with the property [u].
type corec incr⟨u:ι→ο,m:ι⟩ = {} →? ∃y:ι, {hd : y∈nat; le : m ≤ y; ok : u⟨y⟩; tl : incr⟨u,S[y]⟩}
type cell⟨o,u:ι→ο,m:ι⟩ = ∃y:ι, {hd : y∈nat; le : m ≤ y; ok : u⟨y⟩; tl : incr^o⟨u,S[y]⟩}

val rec map_incr : ∀o, ∀u v:ι→ο, ∀m:ι, (∀y:ι, u⟨y⟩ →? v⟨y⟩) ⇒ incr^o⟨u,m⟩ ⇒ incr^o⟨v,m⟩ =
  fun g s _ {
    let c = s {};
    {hd = c.hd, le = c.le, ok = g c.ok, tl = map_incr g c.tl}
  }

val rec leq_add : ∀m n∈nat, m ≤ m + n = fun m n {
  case m { 0 → zero_leq n | S[m] → leq_add m n }
}
val rec leq_shift : ∀k m y m'∈nat, m' ≤ S[k] + m ⇒ m ≤ y ⇒ m' ≤ k + S[y] = fun k m y m' h1 h2 {
  case k { 0    → leq_trans m' S[m] S[y] {} {}
           S[k] → case m' { 0 → qed | S[m'] → deduce m' ≤ S[k + m]; leq_shift k m y m' {} {} } }
}

// We drop the numbers that are smaller than [m'].
val rec skip : ∀u:ι→ο, ∀k m m'∈nat, m' ≤ k + m ⇒ incr⟨u,m⟩ →? cell⟨∞,u,m'⟩ = fun k m m' h s {
  let c = s {};
  let y = c.hd;
  let _ = c.le;
  if leq m' y { {hd = y, le = {}, ok = c.ok, tl = c.tl} } else {
    case k {
      0    → use leq_trans m' m y {} {}; ✂
      S[k] → use leq_shift k m y m' {} {}; skip k S[y] m' {} c.tl
    }
  }
}

def ok⟨c,a,y:ι⟩ = (c ≡ true →? a y ≡ true) × (c ≡ false →? a y ≡ true →? bot)
def inter⟨b:ι,n:ι,y:ι⟩ = ∀i:ι, i∈nat →? i < n →? ok⟨b i, ψ⟨i⟩, y⟩
def both⟨b:ι,n:ι,y:ι⟩ = inter⟨b,n,y⟩ × ψ⟨n⟩ y ≡ true
def inf⟨b:ι,i:ι⟩ = ∀m:ι, m∈nat →? incr⟨both⟨b,i⟩, m⟩
def good⟨b:ι,n:ι⟩ =
  ∀i:ι, i∈nat →? i < n →? (b i ≡ true →? inf⟨b,i⟩) × (b i ≡ false →? inf⟨b,i⟩ →? bot)
def agree⟨b1,b2,n⟩ = ∀i:ι, i∈nat →? i < n →? b1 i ≡ b2 i

val rec lt_succ : ∀n∈nat, n < S[n] = fun n { case n { 0 → qed | S[n] → lt_succ n } }
val rec lt_lt_succ : ∀j i k∈nat, j < i ⇒ i < S[k] ⇒ j < k = fun j i k h1 h2 {
  case i { 0 → case j { 0 → ✂ | S[_] → ✂ } | S[i] →
    case k { 0 → case i { 0 → ✂ | S[_] → ✂ } | S[k] →
      case j { 0 → qed | S[j] → lt_lt_succ j i k {} {} } } }
}

val inter_ext : ∀b1 b2∈part, ∀n∈nat, ∀y:ι, agree⟨b1,b2,n⟩ →? inter⟨b1,n,y⟩ →? inter⟨b2,n,y⟩ =
  fun b1 b2 n h p i hi {
    let _ : b1 i ≡ b2 i = h i hi;
    p i hi
  }
val inf_ext : ∀b1 b2∈part, ∀n∈nat, agree⟨b1,b2,n⟩ →? inf⟨b1,n⟩ →? inf⟨b2,n⟩ =
  fun b1 b2 n h p m {
    map_incr (fun q { (inter_ext b1 b2 n h q.1, q.2) }) (p m)
  }

val good_ext : ∀b1 b2∈part, ∀n∈nat, agree⟨b1,b2,n⟩ →? good⟨b1,n⟩ →? good⟨b2,n⟩ =
  fun b1 b2 n h g i hi {
    let _ : b1 i ≡ b2 i = h i hi;
    let hh : agree⟨b1,b2,i⟩ = fun j hj { use lt_trans j i n hj hi; h j {} };
    let hs : agree⟨b2,b1,i⟩ = fun j hj { let _ : b1 j ≡ b2 j = hh j hj; qed };
    let p = g i hi;
    (fun e { inf_ext b1 b2 i hh (p.1 e) }, fun e k { p.2 e (inf_ext b2 b1 i hs k) })
  }

// Two good choices are the same.
val rec unique : ∀b1 b2∈part, ∀n1 n2∈nat, good⟨b1,n1⟩ →? good⟨b2,n2⟩ →?
                   ∀k∈nat, ∀i∈nat, i < k →? i < n1 →? i < n2 →? b1 i ≡ b2 i =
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

// The number [i] is smaller than [n], or equal.
val split : ∀i n∈nat, i < S[n] ⇒ either⟨i < n, i ≡ n⟩ = fun i n h {
  case compare i n { Ls → InL[{}] | Eq → use compare_eq i n {}; InR[{}]
  | Gr → use compare_sym n i; use lt_lt_succ n i n {} h; use compare_refl n; ✂ }
}

val last : ∀b∈part, ∀n∈nat, ∀y:ι, b n ≡ false ⇒ inter⟨b,n,y⟩ →? (ψ⟨n⟩ y ≡ true →? bot) →? inter⟨b,S[n],y⟩ =
  fun b n e q no i hi {
    case split i n hi {
      InL[_] → q i {}
      InR[_] → (fun e { ✂ }, fun _ e { no {} })
    }
  }

// We put each number in the complement of the part [n]. If it is refused, we put it in the
// part and we continue with the next numbers.
val rec sift : ∀o1 o2, ∀b∈part, ∀n∈nat, b n ≡ false ⇒ ∀m1 m2 m∈nat, m1 ≤ m ⇒ m2 ≤ m
    ⇒ (cell⟨o1, both⟨b,n⟩, m1⟩ →? bot) ⇒ (cell⟨o2, inter⟨b,S[n]⟩, m2⟩ →? bot)
    ⇒ incr⟨inter⟨b,n⟩, m⟩ →? bot =
  fun b n e m1 m2 m h1 h2 ct cf s {
    let c = s {};
    let y = c.hd;
    let ok : inter⟨b,n,y⟩ = c.ok;
    use leq_trans m1 m y {} c.le;
    use leq_trans m2 m y {} c.le;
    use leq_refl S[y];
    use leq_succ y;
    use leq_trans m1 y S[y] {} {};
    use leq_trans m2 y S[y] {} {};
    let no : ψ⟨n⟩ y ≡ true →? bot = fun _ {
      ct {hd = y, le = {}, ok = (ok, {}), tl = fun _ {
        save ct { sift b n e S[y] m2 S[y] {} {} (fun x { restore ct x }) cf c.tl } }}
    };
    cf {hd = y, le = {}, ok = last b n {} ok no, tl = fun _ {
      save cf { sift b n e m1 S[y] S[y] {} {} ct (fun x { restore cf x }) c.tl } }}
  }

val lt_neq : ∀i n∈nat, i < n ⇒ eq i n ≡ false = fun i n h {
  case compare i n { Ls → qed | Eq → ✂ | Gr → ✂ }
}

// The choice [c] for the part [n], added to the choices [b].
def put⟨b:ι,n:ι,c:ι⟩ : ι = fun i { if eq i n { c } else { b i } }

val good_put : ∀b∈part, ∀n∈nat, ∀c∈bool, good⟨b,n⟩ →?
                 (c ≡ true →? inf⟨b,n⟩) →? (c ≡ false →? inf⟨b,n⟩ →? bot) →? good⟨put⟨b,n,c⟩,S[n]⟩ =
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

val rec numbers : ∀o, ∀b∈part, ∀m∈nat, incr^o⟨inter⟨b,0⟩,m⟩ = fun b m _ {
  use leq_refl m;
  { hd = m, le = {}, ok = fun i hi { case i { 0 → ✂ | S[_] → ✂ } }, tl = numbers b S[m] }
}

// The choices made before [num], and the numbers of the intersection of the chosen parts.
def state⟨n:ι,b:ι,m:ι⟩ = {num : n∈nat; b : b∈part; good : good⟨b,n⟩; st : incr⟨inter⟨b,n⟩,m⟩}

// We put all the numbers in the complement of the part [n], until we have a contradiction.
val put_false : ∀b∈part, ∀n∈nat, ∀m∈nat, good⟨b,n⟩ →? incr⟨inter⟨b,n⟩,m⟩
                  →? (inf⟨b,n⟩ →? bot) →? state⟨S[n],put⟨b,n,false⟩,m⟩ =
  fun b n m g st p {
    let b' : part = put⟨b,n,false⟩;
    use compare_refl n;
    let ag : agree⟨b,b',n⟩ = fun i hi { use lt_neq i n hi; qed };
    let ag' : agree⟨b',b,n⟩ = fun i hi { use lt_neq i n hi; qed };
    let ct : cell⟨∞,both⟨b',n⟩,m⟩ →? bot = fun c {
      let h : inf⟨b',n⟩ = fun m' _ { use leq_add m' m; skip m' m m' {} (fun _ { c }) };
      p (inf_ext b' b n ag' h)
    };
    let ext : ∀y:ι, inter⟨b,n,y⟩ →? inter⟨b',n,y⟩ = fun q { inter_ext b b' n ag q };
    let st' : incr⟨inter⟨b',n⟩,m⟩ = map_incr ext st;
    use leq_refl m;
    {num = S[n], b = b', good = good_put b n false g (fun e { ✂ }) (fun _ { p }),
     st = fun _ { save cf { sift b' n {} m m m {} {} ct (fun x { restore cf x }) st' } }}
  }

val put_true : ∀b∈part, ∀n∈nat, ∀m∈nat, good⟨b,n⟩
                  →? inf⟨b,n⟩ →? state⟨S[n],put⟨b,n,true⟩,m⟩ =
  fun b n m g h {
    let b' : part = put⟨b,n,true⟩;
    use compare_refl n;
    let ag : agree⟨b,b',n⟩ = fun i hi { use lt_neq i n hi; qed };
    let sub : ∀y:ι, both⟨b,n,y⟩ →? inter⟨b',S[n],y⟩ = fun q i hi {
      case split i n hi {
        InL[_] → inter_ext b b' n ag q.1 i {}
        InR[_] → (fun _ { q.2 }, fun e { ✂ })
      }
    };
    {num = S[n], b = b', good = good_put b n true g (fun _ { h }) (fun e { ✂ }),
     st = map_incr sub (h m)}
  }

val below : ∀b∈part, ∀n∈nat, ∀c∈bool, ∀y:ι, inter⟨put⟨b,n,c⟩,S[n],y⟩ →? inter⟨b,n,y⟩ =
  fun b n c q i hi {
    use lt_neq i n hi;
    use lt_succ n;
    use lt_trans i n S[n] hi {};
    q i {}
  }

// More choices: the intersection is smaller.
def more⟨k0:ι,b0:ι,n:ι,m:ι⟩ = ∃k:ι, ∃b:ι,
  { s : state⟨k,b,m⟩; new : n ≤ k; sub : ∀y:ι, inter⟨b,k,y⟩ →? inter⟨b0,k0,y⟩ }

val one_more : ∀k b:ι, ∀m∈nat, state⟨k,b,m⟩ →? more⟨k,b,S[k],m⟩ = fun m v {
  let b : part = v.b;
  let k = v.num;
  use leq_refl S[k];
  save c {
    { s = put_false b k m v.good v.st (fun h {
            restore c { s = put_true b k m v.good h, new = {}
                      , sub = fun q { below b k true q } } })
    , new = {}, sub = fun q { below b k false q } }
  }
}

// We make the choices for the numbers smaller than [n], if they are not already made.
val rec extend : ∀o, ∀k0 b0:ι, ∀m∈nat, ∀n∈nat^o, state⟨k0,b0,m⟩ →? more⟨k0,b0,n,m⟩ = fun m n v {
  case n {
    0    → use zero_leq v.num; {s = v, new = {}, sub = fun q { q }}
    S[n] →
      let k0 = v.num;
      let b0 = v.b;
      let r : more⟨k0,b0,n,m⟩ = extend m n v;
      let s = r.s;
      let k = s.num;
      let _ = r.new;
      if leq S[n] k { {s = s, new = {}, sub = r.sub} } else {
        let t = one_more m s;
        let _ = t.new;
        use leq_trans S[n] S[k] t.s.num {} {};
        {s = t.s, new = {}, sub = fun q { r.sub (t.sub q) }}
      }
  }
}

// If we make more choices, the intersection is smaller.
val inter_sub : ∀b1 b2∈part, ∀n1 n2∈nat, good⟨b1,n1⟩ →? good⟨b2,n2⟩ →? n1 ≤ n2 →?
                  ∀y:ι, inter⟨b2,n2,y⟩ →? inter⟨b1,n1,y⟩ =
  fun b1 b2 n1 n2 g1 g2 h q i hi {
    use lt_leq i n1 n2 hi h;
    use lt_succ i;
    let _ : b1 i ≡ b2 i = unique b1 b2 n1 n2 g1 g2 S[i] i {} {} {};
    q i {}
  }

// The parts that contain the intersection of the parts chosen before some number.
def large⟨a:ι,m:ι⟩ =
  ∃k:ι, ∃b:ι, {s : state⟨k,b,m⟩; sub : ∀y:ι, y∈nat →? inter⟨b,k,y⟩ →? a y ≡ true}

val all : large⟨full,0⟩ =
  { s = { num = 0, b = full, good = fun i hi { case i { 0 → ✂ | S[_] → ✂ } }
        , st = numbers full 0 }
  , sub = fun y q { qed } }

val dec : ∀a b m:ι, a∈part →? b∈part →? m∈nat →? large⟨b,m⟩
            →? either⟨large⟨cap⟨a,b⟩,m⟩, large⟨cap⟨comp⟨a⟩,b⟩,m⟩⟩ = fun a b m v {
  let n : ∃n:ι, n∈nat | ψ⟨n⟩ ≡ a = χ a;
  let v0 = v.s;
  let r = extend m S[n] v0;
  let s = r.s;
  let k = s.num;
  let c : part = s.b;
  use lt_succ n;
  let _ = r.new;
  use lt_leq n S[n] k {} {};
  let old : ∀y:ι, y∈nat →? inter⟨c,k,y⟩ →? b y ≡ true = fun y q {
    v.sub y (r.sub q)
  };
  if c n {
    InL[{s = s, sub = fun y q { let _ : a y ≡ true = (q n {}).1 {}; let _ = old y q; qed }}]
  } else {
    InR[{s = s, sub = fun y q { if a y { (q n {}).2 {} {} } else { let _ = old y q; qed } }}]
  }
}

// If an element is refused by both parts, we change the most recent choice.
val meet : ∀a b m:ι, a∈part →? b∈part →? m∈nat →? large⟨a,m⟩ →? large⟨b,m⟩ →? large⟨cap⟨a,b⟩,m⟩ =
  fun a b m v w {
    let s1 = v.s;
    let s2 = w.s;
    if leq s1.num s2.num {
      {s = s2, sub = fun y q {
        let _ = w.sub y q;
        let _ = v.sub y (inter_sub s1.b s2.b s1.num s2.num s1.good s2.good {} q);
        qed
      }}
    } else {
      use leq_total s1.num s2.num;
      {s = s1, sub = fun y q {
        let _ = v.sub y q;
        let _ = w.sub y (inter_sub s2.b s1.b s2.num s1.num s2.good s1.good {} q);
        qed
      }}
    }
  }

val follow : ∀a m:ι, a∈part →? m∈nat →? large⟨a,m⟩ →? next⟨large,a,m⟩ = fun a m v {
  let s = v.s;
  let c = s.st {};
  let y = c.hd;
  let _ = v.sub y c.ok;
  {hd = y, le = c.le, ok = {}, tl = {
    s = {num = s.num, b = s.b, good = s.good, st = c.tl}, sub = v.sub}}
}

val ultrafilter : filter⟨large⟩ = {all = all, dec = dec, cap = meet, next = follow}

val ramsey_ac : ∀f:ι, f∈(nat ⇒ nat ⇒ bool) →? either⟨clique⟨f,true⟩, clique⟨f,false⟩⟩ =
  fun f { ramsey_filter f ultrafilter }

// A clique with [n] elements and its color, from the ultrafilter.
val find : (nat ⇒ nat ⇒ bool) ⇒ nat ⇒? bool × list⟨nat⟩ = fun f n {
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
val compare_both : (nat ⇒ nat ⇒ bool) ⇒ nat ⇒? {} = fun f n {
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
