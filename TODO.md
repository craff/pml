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

When a lot of code uses `lib`, it can not change any more. So it must be right now: the names, the
statements, the order of the arguments and the list of the axioms.

- **Always**: clean `lib`, and first the new files. Few and short axioms, short statements, nothing written
  twice, nothing that is not general.
- [x] What does `indexes⟨i⟩` (`lib/index.pml`) cost in a compiled program? Nothing: 0.23 s for a loop on
      an array, with it or written for `uint64`.
- [x] A merge of arrays that is proved to be the merge of the lists, for all the types of indices (#223).
- [x] The parallel one (#225).
- [x] A parallel sort of arrays, proved (#230). `merge_arrays` and `par_merge` have left `examples`.
- [x] The creation of an array with several tasks, for all the types of indices, proved (#231).
- [x] All the types of indices: a loop on the indices (#234) was what remained for `vector`. Done: `matrix`, `array_part`, `array_ops`,
      `array_search`, `array_stable_sort`, `array_blit`, `array_concat`, `array_fill`. The buffers of the sort stay on `uint64`: nobody sees them. The axioms of the parts are in
      `indexes⟨i⟩`, in the form that keeps it the shortest.
- [x] Move a region inside one array, in place (#221).
- [x] Matrices with all the types of indices, above the one that exists (#233).
- [x] Loops with a `case` on the machine integers, not with a copy in `nat` (`to_nat`) (#234).
- [ ] What is not general goes to `examples`. Done: LU.

## 2. Time to compile `lib`

- **Always**: the slowest automatic proofs, given by the warnings. Give the missing equality with `show`, and
  name the values with `let`. 90 % of the time is in `auto`.
- [ ] Most of the slow ones are lemmas applied to terms that are not values, such as
      `leq_trans (n *ₙ e) u (m *ₙ v)`: the search gives them a name one by one, and types everything again each
      time. The kernel could name them first, when their type says that they are total.
- [ ] Commit the `.mem` files of `lib`? They divide the time by two.

## 3. Calling C, then input and output

The designs are in [C_INTERFACE.md](C_INTERFACE.md) and [GRAPHIC_TOOLKIT.md](GRAPHIC_TOOLKIT.md), with their
questions. Two programs, each one in its repository, are written at the same time as the interface with C, and
follow the last version of PML: **PMLSurf** (surfaces, graphical toolkit) and **PMLHttp** (web server).

- [ ] The other systems: the programs run on Windows (tested with Wine), macOS and FreeBSD, and can be compiled from
      Linux. To do: read the continuous integration on the real systems, then PML itself on Windows.
- [x] An effect for the results that are unknown, for the clock and for C (#165).
- [x] Name a C function in a PML file and call it, without stubs (#171: numbers, #172: opaque types).
- [x] Arrays given to C, only read or changed in place (#173), and expressions of C (#176).
- [x] Files (#177), on Unix and on Windows. Append, standard input and output, directories (#238).
- [x] A definition that depends on the system: `#if` (#172).
- [x] Sockets (#180), with one interface for Linux, macOS, FreeBSD and Windows: `epoll`, `kqueue`, completion ports.
- [x] A thread that waits in C is known by the collector (#188).
- [x] (#236) On Windows, `ask_stop` after Ctrl-C closes the same socket twice.
- [x] IPv6, and the names of machines (#201).
- [ ] The names of machines in PML, above UDP: `getaddrinfo` stops the other tasks of the thread.
- [x] A scheduler in PML for the tasks that wait: `lib/tasks.pml` (#185).
- [x] No task is lost: proved without axioms (`lib/buckets.pml`, `lib/scheduler.pml`, #192).
- [x] After a wait, a task is ready (#193). Only the end of the wait, when a socket is ready, comes from the system.
- [ ] A task that is awake but has not continued when its connection is closed still uses the old number of the socket.
- [ ] `attempt` is needed in a task, because the result of `try` cannot contain a continuation.
- [x] PMLHttp: one page from the memory (#203), about 165000 requests per second with one thread (#209, #210,
      #215), as nginx.
- [x] PMLHttp: files, and a proof that no name leaves the directory (#205).
- [x] A limit to the time that a task waits, and for a client that sends nothing (#206).
- [x] A limit for a whole header (#208).
- [x] PMLHttp: dates, 304 and directories (#207), parts of files (#211), bodies of the requests (#212).
- [x] PMLHttp: several threads (#213).
- [x] PMLHttp: the requests are read in one buffer for each thread, without copies (#214, #215).
- [x] PMLHttp: sendfile on Linux (#216).
- [x] PMLHttp: a thread stops when no client comes, with a test of several threads (#217). Writing the answers in the
      buffer too was not faster: most of the time is now in the system.
- [x] PMLHttp: stop the server from any thread (#220).
- [x] PMLHttp: stop with Ctrl-C or SIGTERM, and for all the programs (#227).
- [x] PMLHttp: a header and its file in the same packet (#226).
- [ ] PMLHttp: `http`, `http_server` and `safe_path` go to the repository PMLHttp? (question) What is for all the programs
      that use sockets stays in `lib`.
- [x] PMLHttp: `Transfer-Encoding: chunked` (#219), a limit for a body that comes slowly (#218).
- [ ] `{ x with … }`: a new type with the same fields breaks the code of the others. The type of `x` is often known.
- [x] PMLHttp: names of fields, addresses and `Host` exactly as in the grammar (#222).
- [ ] After a wait, `out.buffer` has the bytes of another task, and nothing says it: this was the mistake of #219. A type
      that hides the buffer until something is written in it?
- [x] PMLHttp: a pipe in the directory does not block the server, 503 when there are too many open files (#224).
- [x] PMLHttp: when there are too many open files, the thread that accepts the clients waits 100 ms (#240).
- [ ] PMLHttp: reading the disk stops the other tasks. Symbolic links are followed: an option to refuse them?
- [ ] PMLHttp: when it stops, the new clients are refused at once on Linux (#236). On the other systems, they wait until all the threads have finished.
- [x] (#235) PMLHttp: `GET http://host/path`, which the standard asks the servers to accept.
- [ ] The compiler refuses some updates in a record in a record: two records of the same type have the same node in the flow
      graph, so a field that is read at the end of the program counts for both. With `type w = { out : out ; n : uint64 }`
      and an array in `out`: `fun w { let o = put w.out 2u64; { w with out = o } }` is refused, even after `let out = w.out`.
- [ ] PMLHttp: prove that the parser accepts exactly the grammar.
- [ ] The copy of a region of an array (`blit`) moves one element at a time: 36 instructions for each byte
      when the elements have no known representation. This is so for strings as soon as the program has lists of
      strings and lists of characters: in the flow graph, a type written in a file is only one node, so all the lists
      that go through `list⟨a⟩` are mixed. The numbers that are read there are now known by their type (#209). One node
      for each instance of the type would separate the other values too.
- [ ] A warning for `a; b` when the result of `a` is not `{}`? (question in #203)
- [ ] `case` and `let` with an unknown type: it is fixed by the first branch (question in #202).
- [x] Shaders written in PML, for the card and for the processor (#244), scenes and clicks on their objects (#247).
- [x] A window with the same functions on X11, Wayland (#246, #248), Windows and macOS (#249). macOS was never run: GitHub has no machine.
- [x] Letters of any size from fonts TrueType (#252), Unicode (#254), keyboards (#255).
- [x] First objects of an interface, with the proof of the effect of a button (#253), and a field of text (#255).
- [ ] The other objects of an interface, on the four systems at each step (tabs, menus, a border that moves and a text
      with colors are done, #275 and #277, trees and tables with the keyboard, #282 and #283, trackball #285, rich texts #287).
- [ ] Proved: the objects stay in their parent and do not cover each other; the keys that only move the cursor do not change the text.
- [x] Clipboard, undo, and Tab from a text to the next one (#278).
- [ ] Repeated keys on Wayland, accents on macOS, title and border of the window with GNOME.
- [x] First version of PMLSurf: a polynomial, and its surface that is turned with the mouse.
- [x] PMLSurf: the isolation of the roots of CamlSurf (`solve.glsl`), with loops with several variables in the shaders (#258). To compare with the article of the author.
- [x] PMLSurf: a file and an interface to describe the scene, with the proof that they correspond. Points, axes and legends.
- [x] Scenes drawn by the card, with GLSL (#263). Solids of degree 1 and 2, with light, shadows and mirrors (#264).
- [ ] The surfaces of a larger degree in the same scenes (`first_zero` of PMLSurf), with a shadow map if the exact shadows are too slow.
- [ ] A shader on the processor allocates each number and calls a closure for each operation: 100 times slower than Mesa.

- [ ] `pml` keeps too much memory from one file to the next: more than 6 GB for the whole library in one run without `.mem`.

## 4. Integers

- [x] The addition, the subtraction, the comparison and the product with a digit of `bignat` are proved (#241).
- [ ] `big_shift` (a law for `u64_shl`), `big_mul_pow10`, the general product and the division.
- [ ] Integers of any size with an array of `uint32`, proved from `bignat`.
      `nat` is only used for the induction on the size. They are for the programs: no proof computes
      in unary now.

## 5. Benchmarks

- [ ] Check that all the versions of the other programs do the same work. Done: `nqueens`, `rbtree`,
      `binary_trees`, `fannkuch`, `sieve`.
- [ ] In C: `read`, `run_nat_bin`, `tree`.
- [ ] `par_sort`: 8 threads are not faster than one. The minor heaps were too small, which is corrected (1.85 s became
      1.13 s). What remains: a thread waits for the end of the copies of the others, 1.1 s for all the threads. An idea: a
      thread that has not seen any block of another one does not have to wait (its `horizon` is NEVER, and no other thread
      copies its blocks). The rest is the memory: C is not much faster with 8 threads either.
- [ ] `par_array_sort` is slow, and was better compared with C before. With one thread: 1.30 s and 0.89 s in C.
      What we know:
      - the 3 versions do not do the same work: C and OCaml sort in two arrays, and PML makes a new array for each
        merge. Without any parallel merge, PML still needs 1.22 s;
      - so most of the difference is in the sort of the pieces. For `array_sort`, 0.25 s and 0.15 s: 0.04 s in the
        hash, 0.025 s in the copies around the sort (C sorts in place with one half, and we use 3 arrays), and the
        rest in `sort_to`, 1.4 times slower than the same loops in C. In the machine code, the numbers go through the
        registers of the floating point numbers in the insertion sort;
      - find the commit where it was better.
- [ ] The part of the time in the collector, next to each time, if this costs nothing. In C, the same for
      `malloc` and `free`: they are not free either.
- [ ] `nbody` with `update`.
- [ ] The difference with C for `par_lu` (0.46 s and 0.32 s with one thread) and `par_matmul` (0.10 and 0.07).
- [ ] Programs with strings.

## 6. Proofs

- [ ] `par_floyd`: the parallel program gives the shortest paths. The laws of `matrix_change` already say
      that the number of tasks does not change the result.
- [ ] Error of the result of `par_spectral_norm`: axiom of the square root, and the iteration.
- [ ] The conversion of a float to hexadecimal, and back, is the identity.

## 7. Language and runtime

- [ ] The scale of the compiler (#163): 13 200 lines in 23 s without LLVM. The reuse of the blocks (`temporal.ml`) is still
      quadratic. To check a program without proofs is linear: 23 000 lines in 14 s.
- [ ] Every change of the syntax is used everywhere in `lib` and `examples`, not only in new files.
- [ ] A local `open answer` does not use an equation learned before: `m ≡ answer {}` does not give `m ≡ 42`.
- [ ] Overloaded infix symbols, chosen by typing.
- [ ] Implicit arguments, in general: the hypotheses that are only proofs (`{}`), and the dictionaries that are
      found from the types (`indexes⟨i⟩`). See PROJECT.md, section 12.
- [ ] `finally`: if a continuation that is saved inside is used again later, the end is executed twice. Refuse it?
- [ ] Names of another file without `include`: `lib.uint8.u8_leq` gives "Unbound variable lib" today.
- [ ] `use lib.array` instead of `include lib.array`, at the top level only. Both are accepted at first: the change of
      all the files waits for the pull requests to be merged.
- [ ] The type of the elements of `array_make 0u64 9u64 0u64` is `0u64 ∈ uint64`: `array_update` is then refused with
      another number, if the array has no type. See `both` in `tests/compute/update_error.pml`.
- [ ] Later: strong application tried in all the cases, and check afterwards that the argument has no effect. Today, when
      the function is typed first, it is only tried for a value or in a total context. More general, but slower when it fails.
- [ ] Subtyping `?u ⊂ (x∈A) ⇒ B` when `x` contains `?u`: a rule to forget `x∈`, as for `Memb` on the left. The comparison
      did it before #159, which proved false. No known program needs it.
- [ ] `val rec g : nat ⇒ list⟨nat⟩ → nat = fun n l { case n { 0 → n | S[p] → g p (p :: l) } }` is refused: the size of the
      elements must be larger than the one of `p` and the ones of `l`, and there is no maximum. The size `∞` would do.
- [ ] The numbers such as `1000000` use the variables `zero`, `succ` and `dble` of the program, if there are some.
- [ ] `par_sort`: with 8 threads, half of the time is the last merges, `split` and `hash`, by one thread.
- [ ] `check u for t`: the purity asks for `t` and `u` (#146). Once the term is typed, `u` is enough: mark the node (timed).
- [ ] `try` in a function `→`, without a `try` or a `save` around: "Useless delim".
- [ ] `5` for `5u64` when the type is known: with the overloaded infix symbols, because `x + 5` has the same question.
- [x] Fewer reserved words (#198). The ones that have an argument, such as `save` or `show`, stay reserved.
- [ ] Read again the multi-thread part of the runtime.
- [ ] `TEMPORAL.md` and `UPDATE.md` say the same things: remove the first one, after moving what is still useful
      to the second one.
- [ ] The flow of values is the same for all the uses of a small polymorphic function such as `some`: an update in place may be
      refused because of another part of the program (#235, #253). One flow for each use.
- [ ] A list of `n` elements written in a program is checked in a time cubic in `n`: 47 s for 80 numbers.
- [ ] The values that are printed and the constants are computed by the interpreter without limit of time: a picture takes an hour.
- [ ] `print "\x00"` prints nothing.
- [ ] The messages of several objects of an interface need a type each: `button "Clear" Clear` beside another one is refused.
- [ ] Ropes.
- [ ] Patterns inside patterns (#157), also with machine integers (#197): use them everywhere in `lib` and `examples`, after
      the merges. The book explains them (#199).
- [ ] For the bootstrap, and useful before: persistent maps and sets, hash tables, strings that grow.
- [ ] Bound variables in `lib`: compare numbers with the functions of `tests/hoas.pml` on a small example. Then
      system F: the reduction stops (Girard), and keeps the type. In `examples`, and the normalisation in `bench`.
- [ ] Shared state that can go back, as `timed`: an array and a journal.
- [ ] A copy of the polymorphic functions for each representation of their arguments, with the flow per use (`some` is shared by
      the whole program, and refuses updates in place). To measure: the speed and the size of the code.
- [ ] Interface files (`.pmlintf`): first the compiler writes them, see [PROJECT.md](PROJECT.md), section 6.
- [ ] `pml --format`: indentation and 80 columns, written and proved in PML, section 13.
- [ ] The book covers all the language and all the libraries, section 14.
- [ ] `-O0` to `-O3` control the unrolling of the recursive functions and the copies, section 9. To measure for each level.
- [x] Dialogs, a question with two answers, and shortcuts of the keyboard (#265).
- [x] A value keeps what it shares when it is translated (#268).
- [ ] The checker reads all a shared value when it unfolds a definition: 6 GB for a dialog with two buttons. `val close` avoids it.
- [x] The spheres of Dandelin, with the proof, and a clock for the programs with a window (#266).
- [ ] Transparent solids, and texts in a scene (the names of the points). A figure with integers that satisfies the hypotheses of `dandelin`.
- [x] Slider, scrolling, wheel and list (#267). A touchpad sends many small moves: each one counts as a step of the wheel, which is too fast.
- [x] PMLSurf: the language of the scenes, its proof (`text_law`, `file_law`), curves, points, segments, axes, time, and the interface.
- [x] PMLSurf: to read and write the scene, and to change the colors without the text; a perspective, and points and segments with a size in pixels (#271).
- [x] PMLSurf: sizes changed without the text, smooth lines (#274), and a question before a file is overwritten.
- [x] Transparent objects in the scenes, by layers (#279), and the property `opacity` of PMLSurf.
- [x] The analyses of the compiler (#272): PML took 195 s for PMLSurf, and takes 49 s. The code is the same.
- [ ] PMLSurf still takes about 90 s to compile, half of it for LLVM. What was measured: the copies of the recursive functions are 20 % of the code but only 6 s,
      and they make some programs twice as fast, so they stay. What remains: fewer mixed representations (a read of such a field is 90 lines of LLVM),
      and a program that is compiled again only where it changes.

## Asked on 2 January

- [ ] The warnings of `make lib` and of PMLSurf: 43 automatic proofs of one second or more, 28 places with unreachable code.
- [x] Makefiles for PMLSurf and PMLHttp, for a PML that is installed.
- [ ] Toolkit: hide the interface (F10), full screen (F11), the shape of the mouse on the four systems, the scene in a worker.
- [x] PMLSurf: options of the command line, first the name of the scene (#291). One shader for the scene (#292).
- [ ] PMLSurf: all the examples of CamlSurf, which need the functions of x, y and z in the shaders; a quadtree for many small objects.
- [ ] PMLSurf: the right object for each part of a declaration (color, size, opacity, surface); texts only for the expressions.
- [x] F12 shows the card, the system and the speed (#288). The scenes are drawn faster (#289, #290).
