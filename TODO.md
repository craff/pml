# TODO

## Compiler

- Warning when a representation is degraded: a function, a block or an array that
  receives several representations uses a more general one (two registers and a test,
  numbers in blocks, elements of an array that are not packed). The warning should give
  the position of what is degraded, and of the values that have different
  representations. The user could then add a copy (of the function or of the data), so
  that each copy has only one representation.

## Typing

- Variance of the parameters of types.
  - For abstract types, this would accept more programs. Today `f⟨{x:nat; y:nat}⟩` is not
    included in `f⟨{x:nat; ⋯}⟩` for a variable `f : ο→ο`. The sort of `f` should say that it
    is covariant (for instance `ο →⁺ ο`), contravariant or neither, and this should be
    checked when `f` is replaced by a type.
  - For inductive types like `list`, this would only be a shortcut: `list⟨a⟩ ⊂ list⟨b⟩` is
    already proved from `a ⊂ b`, by unrolling the fixpoint and by induction.
  - The variance of the parameters of a fixpoint can be computed from its body: see
    `src/kernel/variance.ml` in the pull request #84, which only used it to direct the
    edges of the flow graph. It must be checked before any use in subtyping, where a
    mistake would be a correctness bug. In particular, it ignores the parameters in terms
    (`t ∈ a`) and in conditions (`a | t ≡ u`).
