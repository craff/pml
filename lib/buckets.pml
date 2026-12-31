// Several values for each number: a tree with the bits of the numbers, the lowest one first. An operation on the
// whole tree starts from the bit [0u64].
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.list
include lib.list_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec

type bucket⟨a⟩ = { key : uint64 ; data : list⟨a⟩ }
// A leaf has at most one bucket, except when two numbers have the same bits up to the depth of the tree: this never
// happens, but no proof needs it.
type rec buckets⟨a⟩ = [ Leaf of list⟨bucket⟨a⟩⟩ ; Node of { even : buckets⟨a⟩ ; odd : buckets⟨a⟩ } ]
val empty : ∀a, buckets⟨a⟩ = Leaf[[]]
val is_even : uint64 ⇒ uint64 ⇒ bool = fun n d { u64_shr n d % 2u64 =? 0u64 }

// One more value [x] for the number [n].
val rec leaf_insert : ∀a, list⟨bucket⟨a⟩⟩ ⇒ uint64 ⇒ a ⇒ list⟨bucket⟨a⟩⟩ = fun l n x {
  case l {
    []     → { key = n, data = x :: [] } :: []
    b :: l → if b.key =? n { { key = b.key, data = x :: b.data } :: l } else { b :: leaf_insert l n x } } }
val rec split : ∀a, ∀o, sized64⟨o⟩ ⇒ bucket⟨a⟩ ⇒ uint64 ⇒ uint64 ⇒ a ⇒ buckets⟨a⟩ = fun k b d n x {
  case k {
    0u64     → Leaf[leaf_insert (b :: []) n x]
    k + 1u64 →
      if is_even b.key d {
        if is_even n d { Node[{ even = split k b (d + 1u64) n x, odd = Leaf[[]] }] }
        else { Node[{ even = Leaf[b :: []], odd = Leaf[leaf_insert [] n x] }] } }
      else {
        if is_even n d { Node[{ even = Leaf[leaf_insert [] n x], odd = Leaf[b :: []] }] }
        else { Node[{ even = Leaf[[]], odd = split k b (d + 1u64) n x }] } } } }
val rec insert : ∀a, buckets⟨a⟩ ⇒ uint64 ⇒ uint64 ⇒ a ⇒ buckets⟨a⟩ = fun t d n x {
  case t {
    Leaf[l] →
      case l {
        []     → Leaf[leaf_insert l n x]
        b :: r →
          if b.key =? n { Leaf[leaf_insert l n x] } else {
          case r { [] → split (sized 64u64) b d n x | _ :: _ → Leaf[leaf_insert l n x] } } }
    Node[t] →
      if is_even n d { Node[{ even = insert t.even (d + 1u64) n x, odd = t.odd }] }
      else { Node[{ even = t.even, odd = insert t.odd (d + 1u64) n x }] } } }

// The values of [n], the last one first.
val rec leaf_find : ∀a, list⟨bucket⟨a⟩⟩ ⇒ uint64 ⇒ list⟨a⟩ = fun l n {
  case l { [] → [] | b :: l → if b.key =? n { b.data @ leaf_find l n } else { leaf_find l n } } }
val rec find : ∀a, buckets⟨a⟩ ⇒ uint64 ⇒ uint64 ⇒ list⟨a⟩ = fun t d n {
  case t {
    Leaf[l] → leaf_find l n
    Node[t] → if is_even n d { find t.even (d + 1u64) n } else { find t.odd (d + 1u64) n } } }

// All the numbers with their values.
val rec fold_leaf : ∀a b, (b ⇒ uint64 ⇒ list⟨a⟩ ⇒ b) ⇒ b ⇒ list⟨bucket⟨a⟩⟩ ⇒ b = fun f acc l {
  case l { [] → acc | b :: l → fold_leaf f (f acc b.key b.data) l } }
val rec fold_buckets : ∀a b, (b ⇒ uint64 ⇒ list⟨a⟩ ⇒ b) ⇒ b ⇒ buckets⟨a⟩ ⇒ b = fun f acc t {
  case t {
    Leaf[l] → fold_leaf f acc l
    Node[t] → let acc = fold_buckets f acc t.even; fold_buckets f acc t.odd } }

// What remains without the values of [n].
val rec leaf_remove : ∀a, list⟨bucket⟨a⟩⟩ ⇒ uint64 ⇒ list⟨bucket⟨a⟩⟩ = fun l n {
  case l { [] → [] | b :: l → if b.key =? n { leaf_remove l n } else { b :: leaf_remove l n } } }
// A node without any value becomes an empty leaf, so [is_empty] only reads the first node.
val is_empty : ∀a, buckets⟨a⟩ ⇒ bool = fun t { case t { Leaf[l] → case l { [] → true | _ :: _ → false } | Node[_] → false } }
val node : ∀a, buckets⟨a⟩ ⇒ buckets⟨a⟩ ⇒ buckets⟨a⟩ = fun e o {
  if is_empty e && is_empty o { Leaf[[]] } else { Node[{ even = e, odd = o }] } }
val rec remove : ∀a, buckets⟨a⟩ ⇒ uint64 ⇒ uint64 ⇒ buckets⟨a⟩ = fun t d n {
  case t {
    Leaf[l] → Leaf[leaf_remove l n]
    Node[t] →
      if is_even n d { node (remove t.even (d + 1u64) n) t.odd } else { node t.even (remove t.odd (d + 1u64) n) } } }

//// The values of each number ////////////////////////////////////////////////

val rec leaf_insert_find : ∀a, ∀l∈list⟨bucket⟨a⟩⟩, ∀n∈uint64, ∀x∈a, leaf_find (leaf_insert l n x) n ≡ x :: leaf_find l n =
  fun l n x {
    use eq_refl64 n;
    case l { [] → qed | b :: l → if b.key =? n { qed } else { use leaf_insert_find l n x; qed } } }
val rec split_find : ∀a, ∀o, ∀k∈sized64⟨o⟩, ∀b∈bucket⟨a⟩, ∀d n∈uint64, ∀x∈a, ¬ b.key =? n ⇒
    find (split k b d n x) d n ≡ x :: [] = fun k b d n x h {
  use leaf_insert_find (b :: []) n x; use leaf_insert_find [] n x;
  case k {
    0u64     → qed
    k + 1u64 →
      if is_even n d { if is_even b.key d { use split_find k b (d + 1u64) n x {}; qed } else { qed } }
      else { if is_even b.key d { qed } else { use split_find k b (d + 1u64) n x {}; qed } } } }
val rec insert_find : ∀a, ∀t∈buckets⟨a⟩, ∀d n∈uint64, ∀x∈a, find (insert t d n x) d n ≡ x :: find t d n = fun t d n x {
  case t {
    Leaf[l] →
      use leaf_insert_find l n x;
      case l {
        []     → qed
        b :: r →
          if b.key =? n { qed } else {
          case r { [] → use split_find (sized 64u64) b d n x {}; qed | _ :: _ → qed } } }
    Node[t] →
      if is_even n d { use insert_find t.even (d + 1u64) n x; qed } else { use insert_find t.odd (d + 1u64) n x; qed } } }

//// The other numbers do not change //////////////////////////////////////////

val rec leaf_insert_other : ∀a, ∀l∈list⟨bucket⟨a⟩⟩, ∀n m∈uint64, ∀x∈a, ¬ n =? m ⇒
    leaf_find (leaf_insert l n x) m ≡ leaf_find l m = fun l n m x h {
  case l {
    []     → qed
    b :: l →
      use leaf_insert_other l n m x {};
      if b.key =? n { use eq_equal b.key n {}; qed } else { if b.key =? m { qed } else { qed } } } }
val rec split_other : ∀a, ∀o, ∀k∈sized64⟨o⟩, ∀b∈bucket⟨a⟩, ∀d n m∈uint64, ∀x∈a, ¬ n =? m ⇒
    find (split k b d n x) d m ≡ leaf_find (b :: []) m = fun k b d n m x h {
  use leaf_insert_other (b :: []) n m x {}; use leaf_insert_other [] n m x {};
  let e : bool = is_even m d;
  case k {
    0u64     → qed
    k + 1u64 →
      use split_other k b (d + 1u64) n m x {};
      if b.key =? m { use eq_equal b.key m {}; if is_even n d { if e { qed } else { qed } } else { if e { qed } else { qed } } }
      else {
        if is_even b.key d { if is_even n d { if e { qed } else { qed } } else { if e { qed } else { qed } } }
        else { if is_even n d { if e { qed } else { qed } } else { if e { qed } else { qed } } } } } }
val rec insert_other : ∀a, ∀t∈buckets⟨a⟩, ∀d n m∈uint64, ∀x∈a, ¬ n =? m ⇒
    find (insert t d n x) d m ≡ find t d m = fun t d n m x h {
  case t {
    Leaf[l] →
      use leaf_insert_other l n m x {};
      case l {
        []     → qed
        b :: r →
          if b.key =? n { qed } else {
          case r { [] → use split_other (sized 64u64) b d n m x {}; qed | _ :: _ → qed } } }
    Node[t] →
      let e : bool = is_even m d;
      if is_even n d { use insert_other t.even (d + 1u64) n m x {}; if e { qed } else { qed } }
      else { use insert_other t.odd (d + 1u64) n m x {}; if e { qed } else { qed } } } }

val empty_find : ∀a, ∀t∈buckets⟨a⟩, ∀d n∈uint64, is_empty t ⇒ find t d n ≡ [] = fun t d n h {
  case t { Leaf[l] → case l { [] → qed | _ :: _ → ✂ } | Node[_] → ✂ } }
val node_find : ∀a, ∀e o∈buckets⟨a⟩, ∀d n∈uint64,
    find (node e o) d n ≡ (if is_even n d { find e (d + 1u64) n } else { find o (d + 1u64) n }) = fun e o d n {
  if is_empty e {
    use empty_find e (d + 1u64) n {};
    if is_empty o { use empty_find o (d + 1u64) n {}; if is_even n d { qed } else { qed } } else { qed } }
  else { qed } }
val rec leaf_remove_find : ∀a, ∀l∈list⟨bucket⟨a⟩⟩, ∀n∈uint64, leaf_find (leaf_remove l n) n ≡ [] = fun l n {
  case l { [] → qed | b :: l → use leaf_remove_find l n; if b.key =? n { qed } else { qed } } }
val rec remove_find : ∀a, ∀t∈buckets⟨a⟩, ∀d n∈uint64, find (remove t d n) d n ≡ [] = fun t d n {
  case t {
    Leaf[l] → use leaf_remove_find l n; qed
    Node[t] →
      if is_even n d { use remove_find t.even (d + 1u64) n; use node_find (remove t.even (d + 1u64) n) t.odd d n; qed }
      else { use remove_find t.odd (d + 1u64) n; use node_find t.even (remove t.odd (d + 1u64) n) d n; qed } } }
val rec leaf_remove_other : ∀a, ∀l∈list⟨bucket⟨a⟩⟩, ∀n m∈uint64, ¬ n =? m ⇒
    leaf_find (leaf_remove l n) m ≡ leaf_find l m = fun l n m h {
  case l {
    []     → qed
    b :: l →
      use leaf_remove_other l n m {};
      if b.key =? n { use eq_equal b.key n {}; qed } else { if b.key =? m { qed } else { qed } } } }
val rec remove_other : ∀a, ∀t∈buckets⟨a⟩, ∀d n m∈uint64, ¬ n =? m ⇒
    find (remove t d n) d m ≡ find t d m = fun t d n m h {
  case t {
    Leaf[l] → use leaf_remove_other l n m {}; qed
    Node[t] →
      let e : bool = is_even m d;
      if is_even n d {
        use remove_other t.even (d + 1u64) n m {}; use node_find (remove t.even (d + 1u64) n) t.odd d m;
        if e { qed } else { qed } }
      else {
        use remove_other t.odd (d + 1u64) n m {}; use node_find t.even (remove t.odd (d + 1u64) n) d m;
        if e { qed } else { qed } } } }

//// Number of values /////////////////////////////////////////////////////////

val rec leaf_size : ∀a, list⟨bucket⟨a⟩⟩ ⇒ nat = fun l { case l { [] → 0 | b :: l → length b.data +ₙ leaf_size l } }
val rec size : ∀a, buckets⟨a⟩ ⇒ nat = fun t { case t { Leaf[l] → leaf_size l | Node[t] → size t.even +ₙ size t.odd } }

val rec leaf_insert_size : ∀a, ∀l∈list⟨bucket⟨a⟩⟩, ∀n∈uint64, ∀x∈a, leaf_size (leaf_insert l n x) ≡ S[leaf_size l] =
  fun l n x {
    case l {
      []     → qed
      b :: l →
        let s = length b.data; let r = leaf_size l;
        if b.key =? n { qed } else { use leaf_insert_size l n x; use add_n_succ s r; qed } } }
val rec split_size : ∀a, ∀o, ∀k∈sized64⟨o⟩, ∀b∈bucket⟨a⟩, ∀d n∈uint64, ∀x∈a,
    size (split k b d n x) ≡ S[length b.data] = fun k b d n x {
  use leaf_insert_size (b :: []) n x; use leaf_insert_size [] n x;
  let s = length b.data; use add_n_zero s; use add_n_succ s 0; use add_n_zero S[s];
  case k {
    0u64     → qed
    k + 1u64 →
      use split_size k b (d + 1u64) n x;
      if is_even b.key d { if is_even n d { qed } else { qed } } else { if is_even n d { qed } else { qed } } } }
val rec insert_size : ∀a, ∀t∈buckets⟨a⟩, ∀d n∈uint64, ∀x∈a, size (insert t d n x) ≡ S[size t] = fun t d n x {
  case t {
    Leaf[l] →
      use leaf_insert_size l n x;
      case l {
        []     → qed
        b :: r →
          if b.key =? n { qed } else {
          case r { [] → use split_size (sized 64u64) b d n x; use add_n_zero (length b.data); qed | _ :: _ → qed } } }
    Node[t] →
      if is_even n d { use insert_size t.even (d + 1u64) n x; qed }
      else { use insert_size t.odd (d + 1u64) n x; use add_n_succ (size t.even) (size t.odd); qed } } }

val empty_size : ∀a, ∀t∈buckets⟨a⟩, is_empty t ⇒ size t ≡ 0 = fun t h {
  case t { Leaf[l] → case l { [] → qed | _ :: _ → ✂ } | Node[_] → ✂ } }
val node_size : ∀a, ∀e o∈buckets⟨a⟩, size (node e o) ≡ size e +ₙ size o = fun e o {
  if is_empty e { use empty_size e {}; if is_empty o { use empty_size o {}; qed } else { qed } } else { qed } }
val rec app_length : ∀a, ∀l m∈list⟨a⟩, length (l @ m) ≡ length l +ₙ length m = fun l m {
  case l { [] → qed | _ :: l → use app_length l m; qed } }

// a + (b + c) in another order.
val add_swap : ∀m n p∈nat, m +ₙ (n +ₙ p) ≡ n +ₙ (m +ₙ p) = fun m n p {
  use nat_add_assoc m n p; use nat_add_comm m n; use nat_add_assoc n m p; qed }
val rec leaf_remove_size : ∀a, ∀l∈list⟨bucket⟨a⟩⟩, ∀n∈uint64,
    length (leaf_find l n) +ₙ leaf_size (leaf_remove l n) ≡ leaf_size l = fun l n {
  case l {
    []     → qed
    b :: l →
      use leaf_remove_size l n; let f = leaf_find l n; let r = leaf_size (leaf_remove l n); let s = length b.data;
      if b.key =? n { use app_length b.data f; use nat_add_assoc s (length f) r; qed }
      else { use add_swap (length f) s r; qed } } }
val rec remove_size : ∀a, ∀t∈buckets⟨a⟩, ∀d n∈uint64, length (find t d n) +ₙ size (remove t d n) ≡ size t = fun t d n {
  case t {
    Leaf[l] → use leaf_remove_size l n; qed
    Node[t] →
      let e = size t.even; let o = size t.odd;
      if is_even n d {
        use remove_size t.even (d + 1u64) n; let r = remove t.even (d + 1u64) n; use node_size r t.odd;
        use nat_add_assoc (length (find t.even (d + 1u64) n)) (size r) o; qed }
      else {
        use remove_size t.odd (d + 1u64) n; let r = remove t.odd (d + 1u64) n; use node_size t.even r;
        use add_swap (length (find t.odd (d + 1u64) n)) e (size r); qed } } }
