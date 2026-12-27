include lib.either
include lib.nat
include lib.list

type pro⟨a,b⟩ = { fst : a; snd : b }

type col_t⟨f,a⟩ = ∃v, v∈a | f v ≡ true
type col_f⟨f,a⟩ = ∃v, v∈a | f v ≡ false

type sstream⟨o,a⟩ = ν_o stream, {} → {hd : a; tl : stream}
type stream⟨a⟩ = sstream⟨∞,a⟩
type stream_t⟨o,f,a⟩ = sstream⟨o,col_t⟨f,a⟩⟩
type stream_f⟨o,f,a⟩ = sstream⟨o,col_f⟨f,a⟩⟩

type cstream⟨o,a⟩ = {hd : a; tl : sstream⟨o,a⟩}
type cstream_t⟨o,f,a⟩ = {hd : col_t⟨f,a⟩; tl : stream_t⟨o,f,a⟩}
type cstream_f⟨o,f,a⟩ = {hd : col_f⟨f,a⟩; tl : stream_f⟨o,f,a⟩}

def to_term⟨s:σ⟩ = λx.restore s x

val rec aux : ∀o1 o2, ∀a, ∀f∈(a⇒bool),
                   (cstream_t⟨o1,f,a⟩ → ∀x,x)
                ⇒ (cstream_f⟨o2,f,a⟩ → ∀x,x)
                ⇒ stream⟨a⟩ → ∀x,x =
  fun f ct cf s {
    let c = s {};
    let hd = c.hd;
    let tl = c.tl;
    if f hd {
      ct { hd = hd, tl = fun _ { save ct { aux f to_term⟨ct⟩ cf c.tl}}}
    } else {
      cf { hd = hd, tl = fun _ { save cf { aux f ct to_term⟨cf⟩ c.tl}}}
    }
  }

val infinite_tape : ∀a, ∀f∈(a ⇒ bool), stream⟨a⟩
                      → either⟨stream_t⟨∞,f,a⟩,stream_f⟨∞,f,a⟩⟩ =
  fun f s {
    save a {
      InL[fun _ { save ct { restore a InR[fun _ { save cf {
                  aux f to_term⟨ct⟩ to_term⟨cf⟩ s }}]}}]
    }
  }

// Streams where each element [x] has the type [u⟨l,x⟩], where [l] contains the previous ones.
type corec hist⟨u:ι→ι→ο,l:ι⟩ = {} → ∃x:ι, { hd : u⟨l,x⟩ ; tl : hist⟨u,(x::l)⟩ }
type chist⟨o,u:ι→ι→ο,l:ι⟩ = ∃x:ι, { hd : u⟨l,x⟩ ; tl : hist^o⟨u,(x::l)⟩ }

// The elements that we can add to both lists: [g] and [h] are the conditions.
type both⟨a,g:ι,h:ι,l1:ι,l2:ι⟩ = ∃x, x∈((a | g l1 x) | h l2 x)

// The elements of a list: [p] is the condition on the element alone.
def elt⟨a,g:ι,p:ι,c:ι⟩ : ι→ι→ο = (l:ι ↦ (x:ι ↦ (x∈((a | g l x) | p x ≡ c))))

// We put [x] in one of the lists, and we keep the next elements that we can still add.
type color⟨a,g:ι,h:ι,p:ι,q:ι⟩ =
  ∀l1 l2 x:ι, x∈((a | g l1 x) | h l2 x) ⇒ stream⟨both⟨a,g,h,l1,l2⟩⟩
    → either⟨stream⟨both⟨a,g,h,(x::l1),l2⟩⟩ | p x ≡ true, stream⟨both⟨a,g,h,l1,(x::l2)⟩⟩ | q x ≡ false⟩

val rec aux2 : ∀o1 o2, ∀a, ∀g h p q:ι, ∀f∈color⟨a,g,h,p,q⟩, ∀l1 l2:ι,
                 (chist⟨o1,elt⟨a,g,p,true⟩,l1⟩ → ∀x,x)
                 ⇒ (chist⟨o2,elt⟨a,h,q,false⟩,l2⟩ → ∀x,x)
                 ⇒ stream⟨both⟨a,g,h,l1,l2⟩⟩ → ∀x,x =
  fun f ct cf s {
    let c = s {};
    let hd = c.hd;
    let tl = c.tl;
    case f hd tl {
      InL[s] →
        ct { hd = hd, tl = fun _ {
            save ct { aux2 f to_term⟨ct⟩ cf s } } }
      InR[s] →
        cf { hd = hd, tl = fun _ {
            save cf { aux2 f ct to_term⟨cf⟩ s } } }
    }
  }

val infinite_tape2 : ∀a, ∀g h p q:ι, ∀f∈color⟨a,g,h,p,q⟩, stream⟨both⟨a,g,h,[],[]⟩⟩
                       → either⟨hist⟨elt⟨a,g,p,true⟩,[]⟩,hist⟨elt⟨a,h,q,false⟩,[]⟩⟩ =
  fun f s {
    save k {
      InL[fun _ { save ct { restore k InR[fun _ { save cf {
                      aux2 f to_term⟨ct⟩ to_term⟨cf⟩ s }}]}}]
    }
  }

// The element [y] has the color [c] with all the elements of [l].
val rec ok : ∀a, (a ⇒ a ⇒ bool) ⇒ bool ⇒ list⟨a⟩ ⇒ a ⇒ bool = fun f c l y {
  case l {
    []   → true
    x::l → if f x y { if c { ok f c l y } else { false } }
           else { if c { false } else { ok f c l y } }
  }
}

def oks⟨f:ι,c:ι⟩ : ι = fun l x { ok f c l x }
def cst⟨c:ι⟩ : ι = fun x { c }
def yes : ι = fun l x { true }

// All the pairs have the color [c].
type one_color⟨a,f:ι,c:ι⟩ = hist⟨elt⟨a,oks⟨f,c⟩,cst⟨c⟩,c⟩,[]⟩

val ramsey2 : ∀a, ∀f∈(a ⇒ a ⇒ bool), stream⟨a⟩
                → either⟨one_color⟨a,f,true⟩,one_color⟨a,f,false⟩⟩ =
  fun f s {
    let a such that f : a ⇒ a ⇒ bool;
    let color1 : color⟨a,oks⟨f,true⟩,oks⟨f,false⟩,cst⟨true⟩,cst⟨false⟩⟩ = fun a1 s {
      let l1, l2 such that s : stream⟨both⟨a,oks⟨f,true⟩,oks⟨f,false⟩,l1,l2⟩⟩;
      let color2 : color⟨both⟨a,oks⟨f,true⟩,oks⟨f,false⟩,l1,l2⟩,yes,yes,
                         (fun y { f a1 y }),(fun y { f a1 y })⟩ = fun a2 s {
        if f a1 a2 { inl s } else { inr s } };
      infinite_tape2 color2 s // could use infinite_tape here
    };
    infinite_tape2 color1 s
  }
