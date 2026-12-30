// Draft: grammars as values, with a parser and a printer. The parser and the printer are accepted, the
// theorem [round_trip] is not finished.
include lib.bool
include lib.nat
include lib.option
include lib.list
include lib.list_proofs

//// Lists //////////////////////////////////////////////////////////////////

// The element [x] is in the list [l].
type rec mem⟨x:τ,l:τ⟩ = ∃hd tl:ι, { eq : l ≡ hd :: tl ; pos : [ Here of hd ≡ x ; Next of mem⟨x,tl⟩ ] }

val rec flat_map : ∀a b, (a ⇒ list⟨b⟩) ⇒ list⟨a⟩ ⇒ list⟨b⟩ = fun f l {
  case l { [] → [] | x::l → f x @ flat_map f l } }

val rec mem_left : ∀a, ∀x∈a, ∀l m∈list⟨a⟩, mem⟨x,l⟩ ⇒ mem⟨x,l @ m⟩ = fun x l m h {
  case l {
    [] → use h.eq; ✂
    y::l → case h.pos {
      Here    → { eq = {}, pos = Here }
      Next[h] → let r = mem_left x l m h; let t = l @ m; { eq = {}, pos = Next[r] } }
  }
}
val rec mem_right : ∀a, ∀x∈a, ∀l m∈list⟨a⟩, mem⟨x,m⟩ ⇒ mem⟨x,l @ m⟩ = fun x l m h {
  case l { [] → h
         | y::l → let r = mem_right x l m h; let t = l @ m; { eq = {}, pos = Next[r] } } }

val rec mem_flat : ∀a b, ∀f∈(a ⇒ list⟨b⟩), ∀l∈list⟨a⟩, ∀x∈a, ∀y∈b, mem⟨x,l⟩ ⇒ mem⟨y,f x⟩ ⇒
    mem⟨y,flat_map f l⟩ = fun f l x y h k {
  case l {
    [] → use h.eq; ✂
    z::l →
      let u = f z; let v = flat_map f l;
      case h.pos {
        Here    → mem_left y u v k
        Next[h] → mem_right y u v (mem_flat f l x y h k) } }
}

//// Grammars ///////////////////////////////////////////////////////////////

// A rule gives a value of type [a] from the values of its parts, of type [b] and [c]. The inverse
// function gives back the parts, if the value comes from this rule.
type inverse⟨a,b,make:τ,split:τ⟩ = ∀x∈a, ∀y∈b, split x ≡ Some[y] ⇒ make y ≡ x
type action⟨a,b⟩ = ∃make split:ι,
  { make : make∈(b ⇒ a) ; split : split∈(a ⇒ option⟨b⟩) ; law : inverse⟨a,b,make,split⟩ }

// A grammar for the values of type [a]: [t] is the type of the tokens, and [s] the one of the whole
// grammar, for the recursive calls.
type rec gram⟨t:ο,s:ο,a:ο⟩ =
  [ Empty of ∃v:ι, { v : v∈a ; law : ∀x∈a, x ≡ v }
  ; Token of ∃read write:ι, { read : read∈(t ⇒ option⟨a⟩) ; write : write∈(a ⇒ option⟨t⟩)
                            ; law : ∀x∈a, ∀c∈t, write x ≡ Some[c] ⇒ read c ≡ Some[x] }
  ; Seq of ∃b c:ο, { l : gram⟨t,s,b⟩ ; r : gram⟨t,s,c⟩ ; act : action⟨a,b × c⟩ }
  ; Alt of { l : gram⟨t,s,a⟩ ; r : gram⟨t,s,a⟩ }
  ; Self of action⟨a,s⟩ ]

type result⟨t,a⟩ = a × list⟨t⟩
type results⟨t,a⟩ = list⟨result⟨t,a⟩⟩

// The value of a rule from the ones of its parts, with what remains to read.
val apply_one : ∀t a b, (b ⇒ a) ⇒ result⟨t,b⟩ ⇒ results⟨t,a⟩ = fun f p { (f p.1, p.2) :: [] }
val apply_two : ∀t a b c, (b × c ⇒ a) ⇒ b ⇒ result⟨t,c⟩ ⇒ results⟨t,a⟩ = fun f y p { (f (y, p.1), p.2) :: [] }
val read_next : ∀t a b c, (b × c ⇒ a) ⇒ (list⟨t⟩ ⇒ results⟨t,c⟩) ⇒ result⟨t,b⟩ ⇒ results⟨t,a⟩ =
  fun f read p { flat_map (apply_two f p.1) (read p.2) }

// All the ways to read the beginning of a list. The first argument is the greatest depth.
val rec parse : ∀t s, nat ⇒ gram⟨t,s,s⟩ ⇒ ∀a, gram⟨t,s,a⟩ ⇒ list⟨t⟩ ⇒ results⟨t,a⟩ = fun n top g l {
  case g {
    Empty[e] → (e.v, l) :: []
    Token[e] → case l { [] → [] | c::l → case e.read c { None → [] | Some[x] → (x, l) :: [] } }
    Alt[e]   → parse n top e.l l @ parse n top e.r l
    Seq[e]   → flat_map (read_next e.act.make (fun l { parse n top e.r l })) (parse n top e.l l)
    Self[e]  → case n { 0 → [] | S[m] → flat_map (apply_one e.make) (parse m top top l) }
  }
}
// The text of a value, if it has one.
val rec print_with : ∀t s, nat ⇒ gram⟨t,s,s⟩ ⇒ ∀a, gram⟨t,s,a⟩ ⇒ a ⇒ option⟨list⟨t⟩⟩ = fun n top g x {
  case g {
    Empty[e] → Some[[]]
    Token[e] → case e.write x { None → None | Some[c] → Some[c :: []] }
    Alt[e]   → case print_with n top e.l x { Some[l] → Some[l] | None → print_with n top e.r x }
    Seq[e]   → case e.act.split x {
      None → None
      Some[p] → case print_with n top e.l p.1 { None → None | Some[u] →
        case print_with n top e.r p.2 { None → None | Some[v] → Some[u @ v] } } }
    Self[e]  → case n { 0 → None | S[m] → case e.split x { None → None | Some[y] → print_with m top top y } }
  }
}

//// Round trip /////////////////////////////////////////////////////////////

// Reading what is printed gives the same value, and what follows it, for all the grammars.
val rec round_trip : ∀t s, ∀n∈nat, ∀top∈gram⟨t,s,s⟩, ∀a, ∀g∈gram⟨t,s,a⟩, ∀x∈a, ∀u m∈list⟨t⟩,
    print_with n top g x ≡ Some[u] ⇒ mem⟨(x,m),parse n top g (u @ m)⟩ = fun n top g x u m h {
  let k = (x,m);
  case g {
    Empty[e] → e.law x; { eq = {}, pos = Here }
    Token[e] → case e.write x { None → ✂ | Some[c] → e.law x c {}; { eq = {}, pos = Here } }
    Alt[e]   →
      let l = u @ m; let v = parse n top e.l l; let w = parse n top e.r l;
      let t = v @ w; show parse n top g l ≡ t;
      case print_with n top e.l x {
        None    → let r : mem⟨k,w⟩ = round_trip n top e.r x u m {}; mem_right k v w r
        Some[_] → let r : mem⟨k,v⟩ = round_trip n top e.l x u m {}; mem_left k v w r }
    Seq[e]   →
      case e.act.split x {
        None    → ✂
        Some[p] →
          case print_with n top e.l p.1 {
            None    → ✂
            Some[v] →
              case print_with n top e.r p.2 {
                None    → ✂
                Some[w] →
                  let y = p.1; let z = p.2; e.act.law x p {}; app_asso v w m; let wm = w @ m;
                  let read = fun l { parse n top e.r l };
                  let r = round_trip n top e.r z w m {};
                  let f = apply_two e.act.make y; let here : mem⟨(x,m),f (z,m)⟩ = { eq = {}, pos = Here };
                  let two : mem⟨(x,m),read_next e.act.make read (y,wm)⟩ =
                    mem_flat f (parse n top e.r wm) (z,m) (x,m) r here;
                  mem_flat (read_next e.act.make read) (parse n top e.l (u @ m)) (y,wm) (x,m)
                    (round_trip n top e.l y v wm {}) two
              }
          }
      }
    Self[e]  →
      case n {
        0    → ✂
        S[q] →
          case e.split x {
            None    → ✂
            Some[y] →
              e.law x y {}; let f = apply_one e.make; let here : mem⟨(x,m),f (y,m)⟩ = { eq = {}, pos = Here };
              mem_flat f (parse q top top (u @ m)) (y,m) (x,m) (round_trip q top top y u m {}) here
          }
      }
  }
}
