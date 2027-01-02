Which records can be written in an old block?
=============================================

This document describes the analysis of `src/compiler/temporal.ml`. When a record is built
while an older one with the same shape is not used any more, the program can write the new
fields in the old block. The analysis finds these constructions. `pml --temporal -c file.pml`
prints them, and why the other ones are refused.

This is the *destructive update* problem (or *aggregate update*), which is well known for the
arrays of functional languages: see the end of this document for what comes from other works.


The question
------------

    let s' = { n = s.n + 1; l = s.l } in …

`s'` can be written in the block of `s` if no execution reads the field `n` of `s` after this
construction. The field `l` does not change, so it can still be read. Three things make this
difficult:

- the block of `s` may be reached by other paths: the caller may have kept it in a variable,
  or in a field of another record;
- the functions are recursive, so the same construction is executed many times, and "after"
  has no meaning for two lines of the program;
- the functions are values: we do not always know which one is called.


The time of an instruction
--------------------------

Each function gives a number to its instructions, in the order of their execution. The *time*
of an instruction that is executed is a word: the numbers of the calls that are in progress,
the oldest first, and then the number of the instruction in its function.

    main:  1: a = f x        f:  1: y = g z        time of the line 2 of f,
           2: b = f a            2: { … }          called by the line 2 of main: 2.2

Two times are compared with the lexicographic order, and this is the order of the execution.
The same word cannot be used twice, because the only loops are recursive calls.


The first difference
--------------------

Suppose that a block is written at the time `w`, and that one of its old fields is read later,
at the time `r`. Let `c` be the longest common prefix of `w` and `r`. It describes one
execution of one function `f`, and `w` and `r` continue with two different numbers `i < j`
of `f`.

- If the block existed before the time `c.i`, `f` can only give it to these two instructions
  with its own variables. So **`f` has a variable that contains the block, or a record from
  which we can reach it, and that is used at `i` and at `j`** (these may be two variables,
  if one of them was read in the other one).
- Otherwise the block has been created during `c.i`, and it comes back in the result of the
  call: this is the case of a variable that is bound to this result.

So we never have to compare the times of two different functions. For each variable of each
function, we compare its uses two by two, in one execution of this function. Two uses in
different branches of a `case` are never in the same execution. This is why recursion is not a
problem: another call of `f` has another time, and it is examined in the function that makes
these two calls.


What the program computes
-------------------------

A *point* is a variable, a field of a record built at some place, or the result of a function.
The points are linked by the flow graph, which comes from the typing: it gives the functions of
an application, and the records of a projection. Each point has a list of uses, with their
number and their branches. A use gives the value to other points (the parameter of a function,
the result, a field), or reads some fields.

1. *Backwards*: for each point, the fields that are read from it, directly or by the functions
   that receive it. There are three sets: read before the end of this use (`now`), later
   (`later`), and read now but whose value is still examined later (`kept`).
2. *Forwards*: for each point, the fields that are read *elsewhere*, after we get the value.
   For a use `u` of a variable, these are the fields read by its other uses which come after
   `u`, and what was already known for the variable itself. This set (`late`) goes to all the
   points that receive the value from `u`.
3. A construction can use the block of a variable `x` if none of the fields that change is in
   `late`, for this construction seen as a use of `x`. Writing is also a use, which conflicts
   with the other writes.

These sets only grow, so this is a least fixpoint. For each set, the number of steps is at most
the number of points multiplied by the number of labels. There is no context: a function has
the same sets for all its calls. It is therefore refused everywhere if one call gives a value
which is used later.

Nothing is known, so the update is refused, for a global value, a variable captured by a
closure (we do not know when it is called), the result of a lazy value, or a recursive value.


Continuations
-------------

`restore` can execute the end of a function several times. The times are not in order any more:
after a jump to the time `s` of a `save`, the program executes again everything that follows `s`
until the end of its `delim`. A value that exists before `s` can be updated the first time, and
read the second time. So a value cannot be updated after a `save` which comes after its creation,
in the same `delim`. A call is like a `save` if the function may capture the continuation of its
caller, which is another fixpoint on the functions.


Verification
------------

There is no formal proof of this analysis. `--temporal` also executes the program (without
compiling it) with these updates: each block remembers which record was written last in each
field, and reading an old one is an error. `tests/compile.sh` does it for all its programs.


Other works
-----------

The problem and most of the ideas are known:

- P. Hudak and A. Bloss, *The aggregate update problem in functional programming systems*,
  POPL 1985: the first analyses, for arrays and a first-order language.
- A. V. S. Sastry, W. D. Clinger and Z. M. Ariola, *Order-of-evaluation analysis for destructive
  updates in strict functional languages with flat aggregates*, FPCA 1993.
- M. Wand and W. D. Clinger, *Set constraints for destructive array update optimization*,
  J. Functional Programming 11(3), 2001. **The times are the same as their *computation
  addresses***: sequences of integers with the lexicographic order. They use them in the
  semantics, to prove that their analysis of propagation, aliases and liveness is correct. The
  language is of first order, with arrays of scalars.
- N. Shankar, *Static analysis for safe destructive updates in a functional language*,
  LOPSTR 2001 (for PVS): a higher-order and strict language. An update is safe if the arrays that
  its argument may return are not alive in the context of the update. Each function has a summary,
  which gives the variables that must not be aliases of a parameter.
- C. Dimoulas and M. Wand, *The higher-order aggregate update problem*, VMCAI 2009: closures
  and arrays that contain arrays, with a control-flow analysis (0-CFA) followed by an analysis
  of the reachable and living values. This is the closest work to ours. The addresses are again
  in the proof.
- P. Amiranoff, A. Cohen and P. Feautrier, *Beyond iteration vectors: instancewise relational
  abstract domains*, SAS 2006: words for each execution of an instruction of a recursive
  program, for dependence analysis and parallelisation.
- N. Mazur, *Compile-time garbage collection for the declarative language Mercury*, PhD thesis,
  KU Leuven, 2004: reuse of the blocks of any structure, for a logic language.
- A. Reinking, N. Xie, L. de Moura and D. Leijen, *Perceus: garbage free reference counting with
  reuse*, PLDI 2021 (Koka, and before it S. Ullrich and L. de Moura, *Counting immutable beans*,
  IFL 2019, for Lean): the test is made during the execution, with reference counts.
- W. Brandon, B. Driscoll et al., *Fully-automatic type inference for borrows with lifetimes*,
  2026 (Morphic): the lifetime of a value is a tree which says where it is used in the order of
  the evaluation, with one part for each branch of a test. This looks like our lists of uses with
  their branches, but it is for reference counting: the test for the updates is made during the
  execution.

We also looked at the articles that cite Wand and Clinger, or Dimoulas and Wand, in public
indexes, which are not complete. One of them is about functional languages: G. Korfiatis,
M. Papakyriakou and N. Papaspyrou, *A type and effect system for implementing functional arrays
with destructive updates*, FedCSIS 2011, where the effects say which arrays a term reads and
writes. The other ones use the proofs (N. Benton, *Simple relational correctness proofs for static
analyses and program transformations*, POPL 2004; V. Koutavas and M. Wand, *Small bisimulations
for reasoning about higher-order imperative programs*, POPL 2006), or are about the copies of
arrays in other languages (N. Lameed and L. Hendren, *Staged static techniques to efficiently
implement array copy semantics in a MATLAB JIT compiler*, CC 2011).

What is different here. We have not found it in these works, but this search is not complete:

- the first difference of two times is the analysis itself, and not only a tool for a proof:
  there is no separate analysis of the aliases, and the variables are compared by pairs of uses;
- the fields are separate: a field that does not change can still be read, and we can read a
  record of which another field has been written;
- the continuations that are used several times.
