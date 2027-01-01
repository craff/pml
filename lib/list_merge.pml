// Merge of sorted lists, and its relation with the insertion sort.
include lib.bool
include lib.order
include lib.list
include lib.list_proofs
include lib.list_sorted
include lib.list_insert_sort

// An element of the first list is before the equal ones of the second list.
val rec merge : ∀a, total_preorder⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ =
  fun o l1 l2 {
    case (l1, l2) {
      ([], _)          → l2
      (x1::r1, [])     → l1
      (x1::r1, x2::r2) → if o.cmp x1 x2 { x1 :: merge o r1 l2 } else { x2 :: merge o l1 r2 }
    }
  }

val merge_nil : ∀a, ∀o∈total_preorder⟨a⟩, ∀l∈list⟨a⟩, merge o l [] ≡ l =
  fun o l { case l { [] → qed | _::_ → qed } }

val rec insert_merge : ∀a, ∀o∈total_preorder⟨a⟩, ∀x∈a, ∀l1 l2∈list⟨a⟩,
    insert o x (merge o l1 l2) ≡ merge o (insert o x l1) l2 =
  fun o x l1 l2 {
    case (l1, l2) {
      ([], [])         → qed
      ([], x2::r2)     → if o.cmp x x2 { qed } else { use insert_merge o x [] r2; qed }
      (x1::r1, [])     → use merge_nil o (insert o x l1); qed
      (x1::r1, x2::r2) → if o.cmp x1 x2 {
                           if o.cmp x x1 { use o.trans x x1 x2 {} {}; qed }
                           else { use insert_merge o x r1 l2; qed }
                         } else {
                           if o.cmp x x2 {
                             use o.total x1 x2;
                             use o.trans x x2 x1 {} {}; qed
                           } else {
                             use insert_merge o x l1 r2;
                             if o.cmp x x1 { qed } else { qed }
                           }
                         }
    }
  }

val rec isort_app : ∀a, ∀o∈total_preorder⟨a⟩, ∀l1 l2∈list⟨a⟩,
    isort o (l1 @ l2) ≡ merge o (isort o l1) (isort o l2) =
  fun o l1 l2 {
    case l1 {
      []   → qed
      x::r → use isort_app o r l2; insert_merge o x (isort o r) (isort o l2)
    }
  }

// The merge of sorted lists is sorted.
val rec merge_sorted : ∀a, ∀o∈total_preorder⟨a⟩, ∀l1 l2∈list⟨a⟩,
    sorted o l1 ⇒ sorted o l2 ⇒ sorted o (merge o l1 l2) = fun o l1 l2 h1 h2 {
  case (l1, l2) {
    ([], _)          → qed
    (_::_, [])       → qed
    (x1::r1, x2::r2) →
      if o.cmp x1 x2 {
        use sorted_tail o x1 r1 {}; use merge_sorted o r1 l2 {} {};
        case r1 { [] → qed | y::s → use sorted_ineq o x1 y s {}; if o.cmp y x2 { qed } else { qed } }
      } else {
        use sorted_tail o x2 r2 {}; use merge_sorted o l1 r2 {} {}; use o.total x1 x2;
        case r2 { [] → qed | y::s → use sorted_ineq o x2 y s {}; if o.cmp x1 y { qed } else { qed } } } } }

//// Insertion from the end /////////////////////////////////////////////////

// A larger element stays after the new one.
val rec merge_last : ∀a, ∀o∈total_preorder⟨a⟩, ∀l∈list⟨a⟩, ∀v e∈a, ¬ o.cmp v e ⇒
    merge o (l @ (v::[])) (e::[]) ≡ merge o l (e::[]) @ (v::[]) =
  fun o l v e h {
    case l {
      []   → qed
      z::r → let vs = v::[]; let rv = r @ vs;
             if o.cmp z e {
               use merge_last o r v e {}; let m = merge o r (e::[]); qed
             } else { qed }
    }
  }

val rec first_last : ∀a, ∀o∈total_preorder⟨a⟩, ∀l∈list⟨a⟩, ∀z v∈a,
    sorted o (z :: (l @ (v::[]))) ⇒ o.cmp z v =
  fun o l z v h {
    case l {
      []   → sorted_ineq o z v [] {}
      y::r → let s = r @ (v::[]);
             use sorted_ineq o z y s {}; use sorted_tail o z (y::s) {};
             use first_last o r y v {}; o.trans z y v {} {}
    }
  }

// A larger element, or an equal one, is put at the end of a sorted list.
val rec merge_end : ∀a, ∀o∈total_preorder⟨a⟩, ∀l∈list⟨a⟩, ∀v e∈a,
    sorted o (l @ (v::[])) ⇒ o.cmp v e ⇒
    merge o (l @ (v::[])) (e::[]) ≡ (l @ (v::[])) @ (e::[]) =
  fun o l v e s h {
    case l {
      []   → qed
      z::r → let rv = r @ (v::[]);
             use first_last o r z v {}; use o.trans z v e {} {};
             use sorted_tail o z rv {}; use merge_end o r v e {} {}; qed
    }
  }

//// In two parts ///////////////////////////////////////////////////////////

// Are all the elements before [h], or equal to it? And is [h] before none of them?
val rec all_before : ∀a, total_preorder⟨a⟩ ⇒ list⟨a⟩ ⇒ a ⇒ bool = fun o l h {
  case l { [] → true | x::l → o.cmp x h && all_before o l h } }
val rec all_less : ∀a, total_preorder⟨a⟩ ⇒ list⟨a⟩ ⇒ a ⇒ bool = fun o l h {
  case l { [] → true | x::l → not (o.cmp h x) && all_less o l h } }

// It is enough to look at the last element if the list is sorted.
val rec last_before : ∀a, ∀o∈total_preorder⟨a⟩, ∀l∈list⟨a⟩, ∀z h∈a, sorted o (l @ (z::[])) ⇒ o.cmp z h ⇒
    all_before o (l @ (z::[])) h = fun o l z h h1 h2 {
  case l {
    []   → qed
    x::l → let s = l @ (z::[]); use first_last o l x z {}; use o.trans x z h {} {}; use sorted_tail o x s {};
           use last_before o l z h {} {}; qed } }
val rec last_less : ∀a, ∀o∈total_preorder⟨a⟩, ∀l∈list⟨a⟩, ∀z h∈a, sorted o (l @ (z::[])) ⇒ ¬ o.cmp h z ⇒
    all_less o (l @ (z::[])) h = fun o l z h h1 h2 {
  case l {
    []   → qed
    x::l → let s = l @ (z::[]); use first_last o l x z {}; use sorted_tail o x s {};
           use last_less o l z h {} {}; if o.cmp h x { use o.trans h x z {} {}; ✂ } else { qed } } }

// The elements of [l] come before the first one of [m], in the first list or in the second one.
val before_first : ∀a, total_preorder⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ ⇒ bool = fun o l m {
  case m { [] → true | y::_ → all_before o l y } }
val less_first : ∀a, total_preorder⟨a⟩ ⇒ list⟨a⟩ ⇒ list⟨a⟩ ⇒ bool = fun o l m {
  case m { [] → true | y::_ → all_less o l y } }
val rec merge_app : ∀a, ∀o∈total_preorder⟨a⟩, ∀l1 m1 l2 m2∈list⟨a⟩, before_first o l1 m2 ⇒ less_first o l2 m1 ⇒
    merge o (l1 @ m1) (l2 @ m2) ≡ merge o l1 l2 @ merge o m1 m2 = fun o l1 m1 l2 m2 h1 h2 {
  case l1 {
    []    →
      case l2 {
        []    → qed
        y::r2 →
          case m1 {
            []   → qed
            x::_ → if o.cmp x y { ✂ } else { use merge_app o l1 m1 r2 m2 {} {}; qed } } }
    x::r1 →
      case l2 {
        []    →
          use merge_nil o r1;
          case m2 {
            []   → use merge_nil o m1; qed
            y::_ → if o.cmp x y { use merge_app o r1 m1 l2 m2 {} {}; qed } else { ✂ } }
        y::r2 →
          if o.cmp x y {
            show before_first o r1 m2 using { case m2 { [] → qed | z::_ → if o.cmp x z { qed } else { ✂ } } };
            use merge_app o r1 m1 l2 m2 {} {}; qed
          } else {
            show less_first o r2 m1 using { case m1 { [] → qed | z::_ → if o.cmp z y { ✂ } else { qed } } };
            use merge_app o l1 m1 r2 m2 {} {}; qed } } } }
