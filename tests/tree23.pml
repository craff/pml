include lib.bool
include lib.nat
include lib.comparison

type rec tree23⟨a⟩ = [
  E ;
  N2 of { l : tree23⟨a⟩; x : a; r : tree23⟨a⟩ } ;
  N3 of { l : tree23⟨a⟩; x : a; m : tree23⟨a⟩; y : a; r : tree23⟨a⟩ } ]

val rec mem : ∀a:ο, (a⇒a⇒cmp) ⇒ a ⇒ tree23⟨a⟩ ⇒ bool =
  fun f z t {
    case t {
      E     → false
      N2[{l, x, r}] →
        case f z x { Ls → mem f z l | Eq → true | Gr → mem f z r }
      N3[{l, x, m, y, r}] →
        case f z x { Ls → mem f z l | Eq → true | Gr →
          case f z y { Ls → mem f z m | Eq → true | Gr → mem f z r }
        }
    }
  }

type add23⟨a:ο⟩ = [
  N1 of tree23⟨a⟩ ;
  N2 of { l : tree23⟨a⟩; x : a; r : tree23⟨a⟩ } ]

val rec add_aux : ∀a:ο, (a⇒a⇒cmp) ⇒ a ⇒ tree23⟨a⟩ ⇒ add23⟨a⟩ =
  fun f x t {
    case t {
    | E     → N2[l=E, x=x, r=E]
    | N2[c] →
       case f x c.x {
       | Ls → case add_aux f x c.l {
              | N1[t] → N1[N2[l=t,x=c.x,r=c.r]]
              | N2[n] → N1[N3[l=n.l,x=n.x,m=n.r,y=c.x,r=c.r]]
              }
       | Eq → N1[t]
       | Gr → case add_aux f x c.r {
              | N1[t] → N1[N2[l=c.l,x=c.x,r=t]]
              | N2[n] → N1[N3[l=c.l,x=c.x,m=n.l,y=n.x,r=n.r]]
              }}
    | N3[c] →
       case f x c.x {
       | Ls → case add_aux f x c.l {
              | N1[t] → N1[N3[l=t,x=c.x,m=c.m,y=c.y,r=c.r]]
              | N2[n] → N2[l=N2[l=n.l,x=n.x,r=n.r]
                           ,x=c.x
                           ,r=N2[l=c.m,x=c.y,r=c.r]]
              }
       | Eq → N1[t]
       | Gr →
       case f x c.y {
       | Ls → case add_aux f x c.m {
              | N1[t] → N1[N3[l=c.l,x=c.x,m=t,y=c.y,r=c.r]]
              | N2[n] → N2[l=N2[l=c.l,x=c.x,r=n.l]
                           ,x=n.x
                           ,r=N2[l=n.r,x=c.y,r=c.r]]
              }
       | Eq → N1[t]
       | Gr → case add_aux f x c.r {
              | N1[t] → N1[N3[l=c.l,x=c.x,m=c.m,y=c.y,r=t]]
              | N2[n] → N2[l=N2[l=c.l,x=c.x,r=c.m]
                           ,x=c.y
                           ,r=N2[l=n.l,x=n.x,r=n.r]]
              }}}
    }
  }

val add : ∀a:ο, (a⇒a⇒cmp) ⇒ a ⇒ tree23⟨a⟩ ⇒ tree23⟨a⟩ =
  fun f x t {
    case add_aux f x t {
      N1[u] → u
      N2[c] → N2[c]
    }
  }

val mem_aux : ∀a:ο, (a⇒a⇒cmp) ⇒ a ⇒ add23⟨a⟩ ⇒ bool =
  fun f x t {
    case t {
      N1[u] → mem f x u
      N2[c] → mem f x N2[c]
    }
  }

val rec height : ∀a:ο, tree23⟨a⟩ ⇒ nat ⇒ bool =
  fun t n {
    case n {
    | Zero →
      case t {
      | E     → true
      | N2[_] → false
      | N3[_] → false }
    | S[p] →
      case t {
      | E     → false
      | N2[c] → and (height c.l p) (height c.r p)
      | N3[c] → and (height c.l p) (and (height c.m p) (height c.r p)) }
    }
  }

val height_aux : ∀a:ο, add23⟨a⟩ ⇒ nat ⇒ bool =
  fun t n {
    case t {
      N1[u] → height u n
      N2[c] → and (height c.l n) (height c.r n)
    }
  }

val and_left : ∀b1 b2∈bool, and b1 b2 ≡ true ⇒ b1 ≡ true =
  fun b1 b2 _ { if b1 { {} } else { ✂ } }

val and_right : ∀b1 b2∈bool, and b1 b2 ≡ true ⇒ b2 ≡ true =
  fun b1 b2 _ { and_left b1 b2 {} }

val add_height_aux : ∀a:ο, ∀f∈(a⇒a⇒cmp), ∀x∈a, ∀n∈nat,
                     ∀t∈(tree23⟨a⟩ | height t n ≡ true),
                     height_aux (add_aux f x t) n ≡ true =
  fun f x {
    fix add_height_aux { fun n t {
      case t {
      | E     → {}
      | N2[c] →
         let _ = f x c.x;
         case n { Zero → ✂ | S[p] →
         let _ = height c.l p;
         let _ = height c.r p;
         let _ = height t n;
         let _ = and_left (height c.l p) (height c.r p) {};
         (case f x c.x {
         | Ls → let _ = add_aux f x c.l;
                let _ = add_height_aux p c.l;
                case add_aux f x c.l {
                | N1[t] → {}
                | N2[n] → let _ = height n.l p;
                          let _ = height n.r p;
                          let _ = and_left (height n.l p) (height n.r p) {};
                          {}
                }
         | Eq → {}
         | Gr → let _ = add_aux f x c.r;
                let _ = add_height_aux p c.r;
                case add_aux f x c.r {
                | N1[t] → {}
                | N2[n] → {}
                }
         })}
      | N3[c] →
         let _ = f x c.x;
         let _ = f x c.y;
         case n { Zero → ✂ | S[p] →
         let _ = height c.l p;
         let _ = height c.m p;
         let _ = height c.r p;
         let _ = height t n;
         let _ = and (height c.m p) (height c.r p);
         let _ = and_left (height c.l p) (and (height c.m p) (height c.r p)) {};
         let _ = and_left (height c.m p) (height c.r p) {};
         case f x c.x {
         | Ls → let _ = add_aux f x c.l;
                let _ = add_height_aux p c.l;
                case add_aux f x c.l {
                | N1[t] → {}
                | N2[n] → let _ = height n.l p;
                          let _ = height n.r p;
                          let _ = and_left (height n.l p) (height n.r p) {};
                          {}
                }
         | Eq → {}
         | Gr →
         case f x c.y {
         | Ls → let _ = add_aux f x c.m;
                let _ = add_height_aux p c.m;
                case add_aux f x c.m {
                | N1[t] → {}
                | N2[n] → let _ = height n.l p;
                          let _ = height n.r p;
                          let _ = and_left (height n.l p) (height n.r p) {};
                          {}
                }
         | Eq → {}
         | Gr → let _ = add_aux f x c.r;
                let _ = add_height_aux p c.r;
                case add_aux f x c.r {
                | N1[t] → {}
                | N2[n] → {}
                }}}}
      }
    }}
  }

val add_height : ∀a:ο, ∀f∈(a⇒a⇒cmp), ∀x∈a, ∀n∈nat,
                 ∀t∈(tree23⟨a⟩ | height t n ≡ true),
                 or (height (add f x t) n) (height (add f x t) S[n]) ≡ true =
  fun f x n t {
    let _ = add_height_aux f x n t;
    let _ = add f x t;
    let _ = add_aux f x t;
    let _ = height (add f x t) n;
    let _ = height (add f x t) S[n];
    case add_aux f x t {
      N1[u] → {}
      N2[c] → if height (add f x t) n { {} } else { {} }
    }
  }

type bal23⟨a:ο⟩ = ∃t n:ι, t ∈ tree23⟨a⟩ | height t n ≡ true

val rec add_aux_ok : ∀a:ο, ∀f∈order⟨a⟩, ∀x∈a,
                   ∀t∈tree23⟨a⟩, mem_aux f.f x (add_aux f.f x t) =
  fun f x t {
    case t {
      E → let _ = f.refl x; qed
      N2[c] →
        case f.f x c.x {
          Ls → let _ = add_aux_ok f x c.l;
               case add_aux f.f x c.l {
                 N1[u] → qed
                 N2[n] → case f.f x n.x { Ls → qed | Eq → qed | Gr → qed }
               }
          Eq → qed
          Gr → let _ = add_aux_ok f x c.r;
               case add_aux f.f x c.r {
                 N1[u] → qed
                 N2[n] → case f.f x n.x { Ls → qed | Eq → qed | Gr → qed }
               }
        }
      N3[c] →
        case f.f x c.x {
          Ls → let _ = add_aux_ok f x c.l;
               case add_aux f.f x c.l { N1[u] → qed | N2[n] → qed }
          Eq → qed
          Gr →
            case f.f x c.y {
              Ls → let _ = add_aux_ok f x c.m;
                   case add_aux f.f x c.m {
                     N1[u] → qed
                     N2[n] → case f.f x n.x { Ls → qed | Eq → qed | Gr → qed }
                   }
              Eq → qed
              Gr → let _ = add_aux_ok f x c.r;
                   case add_aux f.f x c.r { N1[u] → qed | N2[n] → qed }
            }
        }
    }
  }

val add_ok : ∀a:ο, ∀f∈order⟨a⟩, ∀x∈a, ∀t∈tree23⟨a⟩, mem f.f x (add f.f x t) =
  fun f x t {
    let _ = add_aux_ok f x t;
    case add_aux f.f x t { N1[u] → qed | N2[c] → qed }
  }

// Is there an element that satisfies the predicate ?
val rec exist : ∀a:ο, (a⇒bool) ⇒ tree23⟨a⟩ ⇒ bool =
  fun p t {
    case t {
      E     → false
      N2[c] → exist p c.l || p c.x || exist p c.r
      N3[c] → exist p c.l || p c.x || exist p c.m || p c.y || exist p c.r
    }
  }

val exist_aux : ∀a:ο, (a⇒bool) ⇒ add23⟨a⟩ ⇒ bool =
  fun p t {
    case t {
      N1[u] → exist p u
      N2[c] → exist p N2[c]
    }
  }

// The insertion does not lose any element.
val rec exist_ok : ∀a:ο, ∀f∈(a⇒a⇒cmp), ∀p∈(a⇒bool), ∀x∈a,
                  ∀t∈(tree23⟨a⟩ | exist p t ≡ true),
                  exist_aux p (add_aux f x t) ≡ true =
  fun f p x t {
    case t {
      E → qed
      N2[c] →
        case f x c.x {
          Ls → if exist p c.l {
                 let _ = exist_ok f p x c.l;
                 case add_aux f x c.l {
                   N1[u] → qed
                   N2[n] → if exist p n.l { qed } else { if p n.x { qed } else {
                           qed }}
                 }
               } else {
                 case add_aux f x c.l {
                   N1[u] → if exist p u { qed } else { if p c.x { qed } else {
                           qed }}
                   N2[n] → if exist p n.l { qed } else { if p n.x { qed } else {
                           if exist p n.r { qed } else { if p c.x { qed } else {
                           qed }}}}
                 }
               }
          Eq → qed
          Gr → if exist p c.r {
                 let _ = exist_ok f p x c.r;
                 case add_aux f x c.r {
                   N1[u] → if exist p c.l { qed } else { if p c.x { qed } else {
                           qed }}
                   N2[n] → if exist p c.l { qed } else { if p c.x { qed } else {
                           if exist p n.l { qed } else { if p n.x { qed } else {
                           qed }}}}
                 }
               } else {
                 case add_aux f x c.r {
                   N1[u] → if exist p c.l { qed } else { if p c.x { qed } else { qed }}
                   N2[n] → if exist p c.l { qed } else { if p c.x { qed } else { qed }}
                 }
               }
        }
      N3[c] →
        case f x c.x {
          Ls → if exist p c.l {
                 let _ = exist_ok f p x c.l;
                 case add_aux f x c.l {
                   N1[u] → qed
                   N2[n] → if exist p n.l { qed } else { if p n.x { qed } else {
                           qed }}
                 }
               } else {
                 case add_aux f x c.l {
                   N1[u] → if exist p u { qed } else { if p c.x { qed } else {
                           if exist p c.m { qed } else { if p c.y { qed } else {
                           qed }}}}
                   N2[n] → if exist p n.l { qed } else { if p n.x { qed } else {
                           if exist p n.r { qed } else { if p c.x { qed } else {
                           if exist p c.m { qed } else { if p c.y { qed } else {
                           qed }}}}}}
                 }
               }
          Eq → qed
          Gr →
            case f x c.y {
              Ls → if exist p c.m {
                     let _ = exist_ok f p x c.m;
                     case add_aux f x c.m {
                       N1[u] → if exist p c.l { qed } else { if p c.x { qed } else {
                               qed }}
                       N2[n] → if exist p c.l { qed } else { if p c.x { qed } else {
                               if exist p n.l { qed } else { if p n.x { qed } else {
                               qed }}}}
                     }
                   } else {
                     case add_aux f x c.m {
                       N1[u] → if exist p c.l { qed } else { if p c.x { qed } else {
                               if exist p u { qed } else { if p c.y { qed } else {
                               qed }}}}
                       N2[n] → if exist p c.l { qed } else { if p c.x { qed } else {
                               if exist p n.l { qed } else { if p n.x { qed } else {
                               if exist p n.r { qed } else { if p c.y { qed } else {
                               qed }}}}}}
                     }
                   }
              Eq → qed
              Gr → if exist p c.r {
                     let _ = exist_ok f p x c.r;
                     case add_aux f x c.r {
                       N1[u] → if exist p c.l { qed } else { if p c.x { qed } else {
                               if exist p c.m { qed } else { if p c.y { qed } else {
                               qed }}}}
                       N2[n] → if exist p c.l { qed } else { if p c.x { qed } else {
                               if exist p c.m { qed } else { if p c.y { qed } else {
                               if exist p n.l { qed } else { if p n.x { qed } else {
                               qed }}}}}}
                     }
                   } else {
                     case add_aux f x c.r {
                       N1[u] → if exist p c.l { qed } else { if p c.x { qed } else {
                               if exist p c.m { qed } else { if p c.y { qed } else {
                               qed }}}}
                       N2[n] → if exist p c.l { qed } else { if p c.x { qed } else {
                               if exist p c.m { qed } else { if p c.y { qed } else {
                               qed }}}}
                     }
                   }
            }
        }
    }
  }

val add_exist : ∀a:ο, ∀f∈(a⇒a⇒cmp), ∀p∈(a⇒bool), ∀x∈a,
                ∀t∈(tree23⟨a⟩ | exist p t ≡ true), exist p (add f x t) ≡ true =
  fun f p x t {
    let _ = exist_ok f p x t;
    case add_aux f x t { N1[u] → qed | N2[c] → qed }
  }
