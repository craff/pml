# Is `update` correct?

`update y { … }` builds a new record in the block of the old one, `y`. This document gives an
algorithm that decides when this is invisible, and a sketch of the proof.

It starts from Dimoulas and Wand, *The Higher-order Aggregate Update Problem* (VMCAI 2009), which
extends Wand and Clinger, *Set Constraints for Destructive Array Update Optimization* (JFP 2001).
What we keep from them:

- the algorithm asks **one question** at the update: *can the rest of the program still read the
  old block?* It never compares the dates of two reads;
- the proof uses dates which are lists of positions, with the lexicographic order. They are not
  in the algorithm.

What is new here, and needs its own proof:

- **fields**: the old record can still be read, if it is not in a field that changes;
- **paths**: the nodes of a tree come from the same construction, and are distinguished by the
  fields that lead to them.

Status: this is a sketch. What is not proved is listed at the end.

## 1. Language

### Terms

We write the terms in **A-normal form**: each intermediate result has a name, given by a `let`. So
the arguments of functions, constructors and projections are always variables. For instance,
`f (g x) y.a` is written

    let u = y.a in let v = g x in f v u

The order of evaluation can be read directly: it is the order of the `let`. (PML evaluates the
arguments from right to left, so `y.a` comes first.) The compiler does not need this form, it is
only used here to have fewer cases. With `i` for the name of a field:

    t ::= x | e | let x = e in t | case x { C[y] → t | … }
    e ::= f x₁ … xₙ                 application
        | fun x { t }               function
        | { i = xᵢ, … }             record
        | x.i                       projection
        | C[x]                      constructor
        | update y { i = xᵢ, … }    record, written in the place of the record y

### Memory

A **block** is a piece of memory allocated by the program: some consecutive words, with an address. A
record is a block with one word for each field. A **location** `ℓ` is the address of a block,
and the **store** `Σ` gives the content of each location: `Σ(ℓ).i` is the value of the field `i`. A value
is a location, or something without a block (a machine integer, a constructor without argument).

An environment `ρ` gives the values of the variables. A configuration is `⟨t, ρ, K, Σ⟩`, where `K` is
the stack: a list of frames `(x, t, ρ′)`, which wait for the value of `x` to continue with `t`. An
*activation* is one execution of the body of a function.

### Constructors

Consider a tree `x = Node[n]`, where `n = { l = …, k = …, r = … }`. The compiler does not allocate two
blocks, but only one, with the constructor in its first word:

    x, n ──→ | Node | l | k | r |

So `x` and `n` are two names of the same location, and

- `case x { … }` reads the first word. We consider it as a field, called `tag`;
- `n.k` reads the field `k` of this block, even if the program only updates `x`.

If the argument is not a record, as in `x = Some[v]`, there are two things: the block of `Some`, which
contains `v`, and the value `v`, which may be another block:

    x ──→ | Some | v |        v ──→ | … |

### Accesses and paths

Later, we need to say where a value is inside another one. An **access** goes from a value to one of
its parts. It is a notation, not a step of the execution, and there are two kinds:

- `.i`, the field `i` of a record;
- `.C[]`, the argument of the constructor `C`: it goes from `C[v]` to `v`.

A **path** is a list of accesses. For the tree above:

| written       | what it is                         | block                          |
|---------------|------------------------------------|--------------------------------|
| `x`           | the tree                           | the one of the root            |
| `x.Node[]`    | its record, `n`                    | the same                       |
| `x.Node[].r`  | the right subtree, `n.r`           | the one of this subtree        |

**The access `.C[]` may stay in the same block**, while the access to a field never does. With
`Some[v]`, the access `.Some[]` goes to another block. The analysis does not try to know in which case it
is, and accepts both: when it compares two places, `x` and `x.C[]` are possibly the same location.
(Even for a record we cannot be sure: when only one field is used by the program, the compiler
replaces the record by this field, so `Node[n]` becomes like `Some[v]`.)

### Update

An `update` that gives `y.i` again to the field `i` *keeps* this field. The other ones are its
*changes*.

Two semantics:

- **copy**: `update` allocates a new location. The store never changes, it only grows;
- **place**: `update` writes the changes in the location of `y`, and returns it.

The question is about the copy semantics only: this is where all the reasoning is done, because
its store is immutable.

## 2. When is an update invisible?

We run the same program with the two semantics, and we compare the two executions. We need two
relations, which must not be confused.

### Versions: `a ≈ b`

This relation is **between two locations of the copy semantics**, and it is about their history, not
about their content. Each time that an update of `ℓ` returns `ℓ′`, we write `ℓ → ℓ′`. Then `≈` is the least
equivalence that contains `→`, and we say that `a` and `b` are **versions** of the same block:

    let t  = { x = 0, y = 0 }           t → t₁ → t₂
    let t₁ = update t  { x = 1, … }     t → t₃
    let t₂ = update t₁ { x = 2, … }
    let t₃ = update t  { x = 3, … }     t ≈ t₁ ≈ t₂ ≈ t₃

It is not the observational equivalence. The versions of a block are usually **different** for the
program: here `t.x`, `t₁.x`, `t₂.x` and `t₃.x` are 0, 1, 2 and 3. On the contrary, two records built
separately with the same fields cannot be distinguished by the program, but they are not
versions of each other. What `a ≈ b` means is that `a` and `b` are **the same block of memory** when
all these updates are done in place. So a write in one of them changes the other.

### The same value in the two semantics: `v ∼ w`

This one is between a value `v` of the copy semantics and a value `w` of the place semantics. A map
`f` sends each location of the first one to a location of the second one: `f ℓ` is where the
block `ℓ` is, or was, in the place semantics. Then `v ∼ w` if

- `v` and `w` are the same integer, or the same constructor without argument;
- or `v` is a location and `w = f v`;
- or they are closures of the same function, and their variables are related by `∼`.

`f` sends all the versions of a block to the same location. This is why it cannot give the content:
if `t ∼ w`, the field `x` of `w` is maybe already the one of `t₁`. The theorem says that nobody
looks at it. (In Dimoulas and Wand, `f` is injective: the old location leaves its domain, because the
whole block is dead. We cannot do this, since other fields are still read.)

### Safe updates

**The idea.** When the update of `ℓ` into `ℓ′` is done in place, everybody who has `ℓ` now sees `ℓ′`. So
the execution in place is the one where `ℓ` is replaced by `ℓ′` everywhere: in the stack, in the
environments and in the store. The update is invisible if this replacement does not change the
result:

> `⟨ℓ′, K, Σ⟩` and `⟨ℓ′, K, Σ⟩[ℓ := ℓ′]` are observationally equivalent.

In other words, `ℓ` and `ℓ′` are equivalent **for the rest of this program**, with all its possible
executions. It is important not to ask it for all contexts: a context can read any field, so `ℓ` and
`ℓ′` would need to have the same content, and only the useless updates would be accepted.

This property is not decidable. We use a sufficient condition: the rest of the program never
reads a field where `ℓ` and `ℓ′` may be different, that is a field of `C`. (It is not necessary: the
program may read this field and give the same result.) The relation `≈` appears because there are
several updates: `ℓ` was maybe itself written in the block of an older version, which has
been replaced by `ℓ` in the same way, so reading this older version is also reading `ℓ`.

A **read** of `(a, i)` is a projection `x.i` where `x` is `a`, a case analysis of `a` (for `i = tag`), **or
an update of `a` that keeps `i`**.

**Definition.** An update of `ℓ` with changes `C` is *safe* if, after it, there is no read of `(a, i)`
with `i ∈ C` and `a ≈ ℓ`, for the locations `a` that exist just before this update.

**Theorem 1.** If all the updates done in place are safe, the two semantics give the same result.

*Proof.* We follow the two executions together. The terms are the same, the environments and the
stacks are related by `∼`, and for the two stores `Σ` (copy) and `Σ*` (place):

> (I) if `(a, i)` is read later, then `Σ(a).i ∼ Σ*(f a).i`.

- *Projection, case*: this is a read, so (I) gives related values, and the executions go on together.
- *Allocation*: `f` is extended with a fresh location.
- *Update of `ℓ` into `ℓ′`, done in place*: the block is `m = f ℓ`, and we take `f ℓ′ = m`. Only the fields
  `C` of `m` are written. Let `(a, i)` be read later. If `f a ≠ m`, nothing has changed. Otherwise
  `a ≈ ℓ`, since only the updates give the same location twice, and there are three cases:
  - `a = ℓ′` and `i ∈ C`: the value has just been written.
  - `a = ℓ′` and `i ∉ C`: the update keeps `i`, so it is a read of `(ℓ, i)`, and (I) was true for
    `(ℓ, i)` just before. The field is not written, and `Σ(ℓ′).i = Σ(ℓ).i`.
  - `a` existed before: the update is safe, so `i ∉ C`, and the field is not written.
- *Update done by a copy*: like an allocation. ∎

Three programs show that each word counts (all are refused by a correct analysis):

    let u = update t { x = 0, y = t.y }; let w = update t { x = k, y = 1 }     where k = t.x
        -- w keeps x of t: it is a read of (t, x)
    let u = update t { x = 0, y = t.y }; let w = update u { x = u.x, y = 1 }; t.y
        -- t.y was allowed after the first update, not after the second one
    let u = update t { x = 0, y = t.y }; let w = update t { x = 1, y = t.y }; u.x
        -- u is a newer version than t

## 3. Dates

**Lemma 1.** Without continuations, a position of a body is evaluated at most once in an
activation. So in a given activation, a variable has one value, two positions `p < q` which are
both evaluated are evaluated in this order, and two exclusive branches are not both evaluated.

*Proof.* The only loop is recursion, which starts another activation. ∎

**Lemma 2 (frames).** Let an update be done in an activation `A₀`, called at the position `q₁` of
`A₁`, itself called at `q₂` of `A₂`, etc. What is executed after the update is: the rest of `A₀`,
then the rest of `A₁` after `q₁`, then the rest of `A₂` after `q₂`, etc. Each read is executed by
one of these rests, *directly or in a function that it calls*.

*Proof.* This is the stack `K`. ∎

This is what replaces the comparison of two lists. If we write the date of a read as the list
of the calls in progress, the frame `Aₖ` of lemma 2 is where the two lists have their first
difference. The algorithm goes up along the list of the update only, and the list of the read is
hidden in *directly or in a function that it calls*.

## 4. Places

In an activation, a **place** is a set of locations, written `(x, π)`:

- `x` is a variable, or the result of a call;
- `π` is a path (section 1), *exact* (the location is at the end of the path) or *inside* (it is
  strictly under it). Only the first 3 fields are kept; a longer path becomes *inside*. The accesses
  `.C[]` are in the path, but they are not counted when a field follows.

The fields of a path are the ones of records and constructors only. But *inside* means everything
that can be reached, also through the closures, the lazy values and the arrays: an old version that is
hidden there may be read by the caller. What we get from an array, or from a closure that we do not
know, is `Top`: all the locations. An array is not a record, and its elements may be of the class `κ` only
if a value of this class is put in an array of the program.

`expand` writes a place with the variables that the activation gets from outside (arguments and
captured variables), and with the blocks built in it:

- an argument or a captured variable: itself;
- a new block, at the end of the path: `Fresh p`, where `p` is the position; with other fields:
  the values given to these fields;
- `update y { … }`: at the end of the path, **the place of `y`**, since it is a version of the
  same block; with other fields, the values given to these fields;
- a call at `p`: the results of the possible functions, where the arguments are replaced. What
  is fresh there becomes `Fresh p`. This is a least fixpoint;
- `force` at `p`: the same, but what is fresh in the suspension `s` becomes `Shared s` and not
  `Fresh p`, because all the `force` of this suspension give the same block (section 9).

**Lemma 3.** Let `P` be a place and `ℓ` one of its locations in an activation. Then a version of
`ℓ` is in one of the places of `expand P`, and `Fresh p` only contains versions of blocks
allocated by the position `p` of this activation.

### Which construction?

The flow gives for each variable `x` the set `flow x` of the constructions (records and
constructors of the source) that may reach it, and for each construction `k` and each of its
fields the set `sons k` of the ones that may be in this field (for a field given by a variable `x`, this is `flow x`). Two constructions are in the same **class** if they may give
versions of the same block. This is the least equivalence such that:

- the record of a constructor is in the class of this constructor, since they are one block;
- `update y { … }` is in the class of all the constructions of `flow y`.

**Lemma 4.** If `a ≈ b`, their constructions are in the same class.

*Proof.* By definition, `≈` is generated by the updates `ℓ → ℓ′`. For each of them, `ℓ` is
the value of `y`, so its construction is in `flow y`, and `ℓ′` is built by the update. ∎

A place **may be** of the class `κ` when

- `(x, whole)`: a construction of `flow x` is in `κ`;
- `(x, π)`, for another path: a construction which is reached from `flow x` by the accesses of `π` in
  `sons` is in `κ`. If `π` is not exact, there are one or more other accesses, by any field. The
  variables of a closure or of a suspension are its fields here, and the elements of all the arrays of
  the program are always added;
- `Fresh`, `Shared` and `Top`: always.

For a class `κ`, a place that may not be of this class is replaced by the empty place. This is done
each time that a rule of `expand` is used: in `insert x t`, `x` may not be a tree, so we do not look at the value that
the caller gives to `x`, which may be `Top`.

There is one exception to the correctness of `flow x`. The compiler replaces a record with one live
field by this field, while the flow is the one of the source. So such a record in `flow x` is
completed with its `sons`.

### The same block?

The question is always about a block `ℓ` with a known class `κ`: the one of the update. `same P Q` is
the least relation such that it is true, **if `P` and `Q` may be of the class `κ`**, and:

1. for `Top` with anything, for `Fresh p` with `Fresh p`, and for `Shared s` with `Shared s`, an
   argument or a captured variable;
2. for two arguments `x ≠ y` of the function, if it is true for the two values given by one of
   its calls. For a captured variable and another one: always;
3. for `(x, π)` and `(x, π′)`:
   - equal paths: true, and also when they only differ by accesses `.C[]`, which may stay in the
     same block;
   - one is a prefix of the other: true if the short one is *inside*, and if it is *exact*, only
     if `cyclic`;
   - the first different fields are `l` and `m`: only if `twice l m`;
4. `twice l m`: a construction or an update of the program puts in `l` and in `m` two values with
   `same`, at any path;
5. `cyclic`: an update of `y`, **in the class `κ`**, puts in a field a value that contains, at any
   path, the same block as `y`.

The places are compared **before** they are expanded. If they start from the same value of the
activation (a variable or the result of the same call), rule 3 is used. Otherwise, the one with the
latest value is replaced by one application of the rules of `expand`, and we compare again. This is more precise than to
expand both first. With `let h = split l` and `split l = { left = …, right = … }`, `h.left` and
`h.right` are compared by `twice left right`, while the expansion gives twice some cells of `l`, and
nothing says any more that they are different. The order changes the precision
only: each time, by lemma 3, a location of the place is in one of the new places.

All of these relations depend on `κ`: there is one `cyclic` for each class.

**Lemma 5.** If `same P Q` is false for the class `κ`, no location of `P` with a construction in `κ` is a
version of a location of `Q`, in any activation.

*Proof.* By lemma 4, if `a ≈ b` and `a` is in `κ`, then `b` is in `κ`. So if `P` or `Q` cannot be of the
class `κ`, there is nothing to prove. For the other cases, we only speak of the locations of `κ`.
By induction on the time, for all the pairs that are false. We prove together: in the
store at this time,

- (T) if `twice l m` is false, there are no location `n` and no `a ≈ b` in `κ` with `a` reachable
  from `n.l` and `b` from `n.m`;
- (C) if `cyclic` is false, no location of `κ` reaches, through one field or more, another version
  of itself.

The store is immutable, so these properties only have to be checked for the new block `n`.
Its fields contain values of the current activation, for which `same` is false at the
construction, so (T) holds. For (C), only a block `n` of `κ` matters. If `n` is a construction it has
no other version. If `n` is a new version of `ℓ`, this update is in `κ`, so its fields do not contain
a version of `ℓ`, because `cyclic` is false.

But a version of `n` may now be reached from an older block `b` which reaches a version of `n`:
nothing has changed for `b`, since `n` is not reachable from it, and the versions that it reaches
were there before. (C) is only about versions of the location at the start of the path, so we have
to exclude that `n ≈ ℓ` is reached from `ℓ₀ ≈ ℓ` older: `n` is new, so it is not reachable from any
older location.

Then the rules: 1 and 2 are clear (for 2, the two locations exist before the call). In 3, two
locations with the same path from the same `x` are the same. If one path is a strict prefix of
the other, one location strictly contains the other, and (C) says that it is not a version of it.
With a first difference `l ≠ m`, the two locations are reachable from `n.l` and `n.m` for the same
`n`, and (T) concludes. ∎

## 5. What does a function read?

`reads f` is the set of the `(P, i)` such that the body of `f` may read the field `i` of `P`,
where `P` is a place from its arguments and its captured variables. It contains:

- the projections, the case analyses, and the fields kept by the updates;
- for a call, the `reads` of all the possible functions, where the arguments are replaced. A lazy
  value is a function called by `force`.

A captured variable of the function that is called has no meaning for the caller. It becomes
`Captured x`, which is only compared by its class.

There is a case where a captured variable has a meaning. A call is **local** if its function is, by
definition, a closure `fun y { t }` built in the same activation (directly, or by a `let`). Then the
variables captured by this closure are the variables of this activation: a captured `x` is replaced by
`x` itself, in `expand`, in `reads` and in step 3 of the algorithm. The same holds for a task and
the activation that creates it, since its call is its creation.

*Proof.* The environment of the closure is the one of its construction. A variable has only one
value in an activation (lemma 1), so it is the same at the call. ∎

If the closure comes from an argument, a field or another call, it may be built by another
activation of the same function: `x` stays `Captured`.

The flow also gives the uses of a construction: **a read is a read of the class `κ` only if a
construction of `κ` reaches its node** (the projection, the case analysis, or the old record of
the update). The other reads are forgotten, even if their place is `Top`.

**Lemma 6.** If a call reads `(ℓ, i)`, with `ℓ` in `κ`, and `ℓ` existed before this call, then a version of `ℓ` is in a
place `P` with `(P, i)` in the set computed for this call.

*Proof.* Induction on the execution of the call, with lemma 3 for the replacement of the arguments
and the correctness of the flow for the possible functions. ∎

## 6. The algorithm

`check(p, P, out)` is the question for the frame where the position `p` has just been executed. `P`
is the place of the old block in this activation, and `out` tells whether a version of it, older
than the result, may be in the result of `p`.

In this frame, if `out` is false, the result of `p` is replaced by the empty place: the new
version can be read. If `p` calls a suspension built in this activation, or creates a task, this is also
done for all its local `force`, since they give the same value. They are not in the rest either: the
body is executed once, and this activation is the frame that we come from. If `out` is true, `P` is also added to the places of the result.

`check(p, P, out)`:

1. **Rest.** For each position `q > p` of the same body, in a compatible branch, and each `(Q, i)`
   read at `q` (directly or by a call) with `i` in the changes: if `same P Q`, **refuse**.
2. **Result.** `out′` is true if a value that may be the result of this function, given at a
   position after `p` or by `p` itself, may contain a location of `P`, at any path.
3. **Up.** For each place of `expand P`:
   - an argument `(x, π)`: for each call `q` of this function, `check(q, (a, π), out′)`, where `a` is
     the value given to `x`;
   - `Fresh`: the block is born in this activation. If `out′`, then for each call `q`,
     `check(q, Fresh q, true)`, or `Shared s` if this function is a suspension. Otherwise it is
     dead: nothing;
   - a captured variable, for a local call or the creation of a task `q`: `check(q, (x, π), out′)`;
   - another captured variable, `Shared s` or `Top`: for each call `q`, `check(q, Captured x, out′)`,
     and the same with `Shared s` and `Top`.

It starts with `check(p, y, out)` for `update y { … }` at `p`, where `out` is true if one of the new
fields may contain, at any path, the same block as `y` (as in `update y { l = y }`). The number of triples is finite.

**Theorem 2.** If the algorithm does not refuse, the update is safe.

*Proof.* Assume that `(a, i)` is read after the update, with `a ≈ ℓ`, `i` in the changes, and `a`
existing at the update. By lemma 2, this read is done by the rest of a frame `Aₖ`. By induction on
`k`, the algorithm calls `check(qₖ, P, out)` with:

- (P) a version of `ℓ` is in the place `P` of `Aₖ`, if a version of `ℓ` is visible in `Aₖ`;
- (O) if `out` is false, the result of `qₖ` does not reach any version of `ℓ` that existed at the
  update.

For `k = 0`, (O) is the initial value of `out`: the result is the new version, its changed fields
do not contain an old one, and neither do the kept fields, by (C). For the next frame, (O) is step 2 with lemma 5, and (P) is step 3: a
block which is visible in the caller was given as an argument, was captured, or is in the result.

In `Aₖ`, the read is done at a position `q > qₖ` (lemma 1), in a place `Q` that contains a version of
`a` (lemma 6). `Q` does not use the result of `qₖ` when `out` is false, by (O). So `same P Q` is true by
lemma 5, and step 1 refuses. ∎

## 7. Examples

**`let h = hide t; let u = bump t; h read`** with `hide a = fun k { k a }`.

1. In `bump b = update b { … }`: `check(update, b, false)`. No rest; the result is the update itself,
   so `out′ = false`. `b` is an argument: up.
2. In `main`: `check(bump t, t, false)`. The rest calls `h read`, which reads `Captured a`. The
   construction of `t` reaches `a`: refused. If `h read` is before `bump t`, it is not in the rest:
   accepted.

**`h a b = read b; bump a`**, called by `h t t`: in `h`, nothing after `bump a`. In the caller, nothing
after `h t t`. Accepted. With `bump a; read b`: `same a b` is true by rule 2, refused.

**`g n t = let u = bump t; read u; g n u`**

1. In `g`: `check(bump t, t, false)`. The rest reads `u`, the result, which is empty: accepted. The
   result of `g n u` is empty too, so `out′ = false`.
2. The call `g n u`: `check(g n u, u, false)`. Nothing after. `expand u = t`, since it is a version
   of `t`: the same question as before, one turn earlier.
3. The first call: `check(g 9 t, t, false)`. What is read after must not be `t`.

**`ins t x = let c = ins n.l x; update t { l = c, k = n.k, r = n.r }`**, where `n` is the record of
`t`.

1. `check(update, t, false)`: no rest, the result is the update, `out′ = false`.
2. The recursive call: `check(ins n.l x, (t, l), false)`. The rest reads `n.k` and `n.r`, so
   `(t, ε)` with the fields `k` and `r`. If a call can change `r` (a tree with insertions on both
   sides), `r` is in the changes. `(t, ε)` is an exact prefix of `(t, l)`: false, since `cyclic` is
   false. Result: `{ l = c, r = n.r }`, where `c` is empty. For `n.r`, `same (t, l) (t, r)` needs
   `twice l r`.
3. `twice l r`: the constructions are `{ l = c, r = n.r }` and its mirror. `expand c` contains
   `Fresh`, and paths that start with `(t, l)`, to compare with `(t, r)`: this is `twice l r` again. It is
   a least fixpoint, so it is false.

If the program builds `{ l = s, k, r = s }` anywhere, `twice l r` is true, and the insertion is
refused.

## 8. What is assumed, and what is not done

Assumed:

1. **The flow is correct**: all the functions that can be called by an application, and all the
   constructions that can reach a captured variable. The compiler already relies on it.
2. **The order is the one of the compiled program.** The analysis works on the intermediate
   language, after the changes of order.
3. **A field that is kept is recognised**: `z` is `y.i` by definition, in the same activation.

Not covered:

4. **Continuations**, see section 9.
5. **Tasks** are not in the proof, see section 9.
6. **Arrays.** Elements are `Top`. The updates of arrays are still checked by `temporal.ml`.
7. **`update young`** has the same condition, and another one for the GC.

Weak points of the proof:

8. In lemma 5, (C) must hold for all versions at the same time. The argument above uses that a new
   location is not reachable from older ones, which is true in the copy semantics, except for the
   values defined by a fixpoint. They are closures, so `Top`, but this should be checked.
9. Lemma 3 uses `Fresh p` for all the blocks allocated by a call: two different ones are not
   distinguished. This is only a loss of precision.
10. The classes need that `flow` and `sons` are correct for all the values, and not only for the ones
    that are read. The compiler already relies on it to remove the dead fields.

## 9. What is special in PML

Dimoulas and Wand have a call by value language where functions have several arguments, without
suspension, thread or control operator. Each difference needs a check.

**Order of evaluation.** The arguments are evaluated from right to left, then the function. The
proof only uses that the order of the positions in a body is the order of the execution (lemma
1). In `f (g x) (h x)`, the positions are `h x`, `g x`, then the calls of `f`. This order is fixed by
PML, it is not a choice of the compiler, so it can be used. A term with several arguments has one
call for each of them, and the body is executed by the last one.

**`lazy`.** The body is executed by the first `force`, and the next ones give the same value again.

- *Date.* A `force` is a call that may execute the body, so the reads of the body are counted at each
  `force`. When it was already forced, this is only a loss of precision.
- *Frame.* The body has at most one activation for each suspension, called by the first `force`,
  so lemma 2 holds.
- *Identity.* This is where the rule of the calls is wrong. The next `force` returns blocks which
  are older than this call: they are not fresh. Without `Shared`, these programs are accepted, and
  they are wrong:

      let l = lazy { mk s }; let a = force l; let b = force l; let c = bump a; read b
      fun l { let a = force l; read (bump a) }        called twice with the same l

- `out` in step 3 does not hide the result of another `force`. It is not needed: this result is a
  `Shared` or a `Captured` place, which is compared as such, whatever `out` is.

**`parallel`.** The same for the identity. The order is only partial: the body is executed at any
time after its creation, and before the end of the first `force`. For a read done by a task,
the caller is the creation, so what follows the creation is the rest. For an update done anywhere,
the tasks that are started before it may not be finished: their reads are added to the rest of each
frame, for the tasks started by this frame or by a function that it calls. A task is finished if it
was forced before, by a local call (section 5) on the same path of the body: then only the tasks that
it has started itself remain. This has to be proved
with a happens-before order instead of the stack.

**`save` and `restore`.** Lemma 1 is false. If a continuation is saved after the construction of
the block and before the update, and is used twice, then the update is done twice, on the same
block, and the first new version may still be used. If it is saved before the construction, each
use builds another block. If it is saved after the update, using it again only repeats the rest,
which has been checked; but the frames of lemma 2 are not the ones of the static calls any more,
since the stack was replaced. The rule should be: no `save` between the construction and the
update, plus the frames of the saved stack in the rest. For now, a program that saves a
continuation is refused.

## 10. State of the implementation

`src/compiler/rest.ml` follows these rules. `--compare-updates` prints its answers next to those of
`temporal.ml`, and `--new-updates` uses them. By default, nothing changes.

Known loss of precision:

- a captured variable may be the same block as any place of its class, if the call is not local;
- a value which is already forced is read again by each `force`, if it is not local.

`tests/random_suspensions.py` hides blocks in closures, lazy values, tasks, records and arrays, and
compares the results with and without updates. `tests/random_updates.py` does it for trees.
