# TODO

What was asked, and is not finished, in the order of the work. The pull requests to read are in
[PRS.md](PRS.md). What is not decided is in [PROJECT.md](PROJECT.md).

**Rule**: the work goes on until each line waits for an answer. At the least doubt, ask.

## The directories

- `lib`: the library of PML. Very clean, proved, and as general as possible. All what is about arrays
  works for all the types of indices.
- `examples`: examples. The code may be for one type of index.
- `tests`: tests for typing and proofs.
- `bench`: tests for the compilation.

## 1. Cleaning of `lib`

- [x] What does `indexes⟨i⟩` (`lib/index.pml`) cost in a compiled program? Nothing: 0.23 s for a loop on
      an array, with it or written for `uint64`.
- [ ] All the types of indices, in this order: `array_part`, `merge_arrays` and `par_merge`, `array_region`,
      `array_insert`, `array_merge`, `array_sort`, `array_ops`, `vector`, `matrix`. Done: `array_search`,
      `array_stable_sort`, `array_blit`, `array_concat`, `array_fill`.
- [ ] Move a region inside one array, in place (`array_blit` refuses it): from the first index or from the
      last one, when the regions overlap.
- [ ] Loops with a `case` on the machine integers, not with a copy in `nat` (`to_nat`): the same files.
- [ ] What is not general goes to `examples`. Done: LU.

## 2. Time to compile `lib`

- [ ] 90 % of the time is in `auto`. 178 proofs take more than 0.1 s: give the missing equality with
      `show`, the slowest ones first (`array_sort.pml`:148, `sum_error.pml`:58).
- [ ] Why does one search take so long? It types the goal again for each branch.
- [ ] Commit the `.mem` files of `lib`? They divide the time by two.

## 3. Calling C, then input and output

The questions are in [PROJECT.md](PROJECT.md).

- [ ] Name a C function in a PML file and call it, without stubs. clang gives its type from the header.
- [ ] The first example: read a file, on Unix, then on Windows.
- [ ] A definition that depends on the system.
- [ ] Sockets, with one interface for all the systems: `epoll` first.
- [ ] A scheduler in PML for the tasks that wait (`examples/scheduler.pml` is a beginning).
- [ ] A small web server, as a test.

## 4. Integers

- [ ] Integers of any size with an array of `uint32`, proved from the examples that exist (`bignat`).
      `nat` is only used for the induction on the size. They are for the programs: no proof computes
      in unary now.

## 5. Benchmarks

- [ ] Check that all the versions of the other programs do the same work. Done: `nqueens`, `rbtree`,
      `binary_trees`, `fannkuch`, `sieve`.
- [ ] In C: `nat`, `read`, `run_nat_bin`, `sort`, `stream`, `subsets`, `tree`.
- [ ] `par_sort` is slower with 8 threads than with one: look at the collections (`PML_GC=stats`).
- [ ] `nbody` with `update`.
- [ ] Programs with strings.

## 6. Proofs

- [ ] Error of the result of `par_spectral_norm`: axiom of the square root, and the iteration.
- [ ] The conversion of a float to hexadecimal, and back, is the identity.

## 7. Language and runtime

- [ ] Overloaded infix symbols, chosen by typing.
- [ ] Read again the multi-thread part of the runtime.
- [ ] Ropes.
