# TODO

What was asked, and is not finished. The pull requests to read are in [PRS.md](PRS.md).

## Compilation of `lib`

- [ ] Time: about 90 % is in `auto`, and a few calls are most of it. Give the missing equality with
      `show` at these places; then see why one search takes 0.3 s.
- [ ] A command or an option that shows the time in `auto`, and its slowest calls.
- [ ] Compile the independent files in parallel.
- [ ] Print the time of each file, next to its name between brackets.
- [ ] Commit the `.mem` files of `lib`, or not? They divide the time by two.

## Cleaning of `lib`

- [ ] Loops on `uint64` with a `case`, not with a copy in `nat` (`to_nat`): `array_blit`, then
      `array_region`, `array_insert`, `array_merge`, `array_sort`, `array_stable_sort`, `array_search`,
      `array_concat`, `merge_arrays`, `par_merge`, `matrix`.
- [ ] `array_blit` for all the types of indices, with `indexes⟨i⟩` (`lib/index.pml`).
- [ ] What is an example, and not a library, goes out of `lib`: LU, and its error.

## Integers

- [ ] Integers with an array of `uint32`, proved. `nat` is only used for the induction on the size.

## Benchmarks

- [ ] The versions of a program do the same work. `nqueens` only counts in C, and builds the solutions
      in PML and OCaml. Check all the others.
- [ ] More programs in C: `array_sort`, `counter`, `list_sort`, `nat`, `queue`, `read`, `search`, `sort`,
      `stream`, `subsets`, `tree`, `run_nat_bin`.
- [ ] Graph: the times under the bars, in the present space.
- [ ] `-O3` gives almost nothing more than `-O2` in PML: explain it.
- [ ] `nbody` with `update`.
- [ ] `par_sort` is slower with 8 threads than with one: look at the collections (`PML_GC=stats`).

## Proofs

- [ ] Error of the result of `par_spectral_norm`: axiom of the square root, and the iteration.
- [ ] The conversion of a float to hexadecimal, and back, is the identity.

## Language and runtime

- [ ] Overloaded infix symbols, chosen by typing.
- [ ] Benchmarks with strings.
- [ ] Read again the multi-thread part of the runtime.
- [ ] Ropes.
