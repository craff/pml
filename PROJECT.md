# PROJECT

Where PML goes: the aims, what is decided, and what is not. The work in progress is in
[TODO.md](TODO.md).

In each part, **decided** comes from the author, **proposed** waits for his answer, and an **open**
question has no answer yet. When a question is solved, it moves to the decisions.

## Already decided, for all the parts

- The licence of PML stays MIT.
- PML is rewritten in PML in the end.
- As little code as possible in the runtime. What LLVM can optimise is left to LLVM.
- The low-level parts do not have to be in PML: a language made for them, with its own proofs, is better
  there, and worse for general programs. PML then calls them (section 1).
- `lib` is clean, proved, and as general as possible.
- The result of the compilation does not depend on the speed of the machine.

## Errors

**Proposed**, from an idea of the author: a function that may fail takes one more argument, `fail`, and does not give
an `option`. What `fail` receives is the proof of the reason. The example is
[examples/product.pml](examples/product.pml): the product of an array, which stops at the first zero.

- The result has a type that says what it is: `∃r, r∈(uint64 | r ≡ product …)`. When the error is caught, the
  value that replaces it must have this type, and the proof given to `fail` is what is needed. So everything is
  proved, with or without an error.
- `delim` around it gives a total function again (`⇒`).
- With a proof that there is no error, `fail` is an impossible case, and nothing remains in the program.
- Time for 20 million calls, where 1 % fail: 0.13 s with a function that gives a value, 0.16 s with an `option`,
  0.40 s with `save`. So `save` costs 13 ns. The stack is not copied, whatever its size, and the updates are allowed.

**Open**
- The equalities do not go through `save` and `restore`: without a precise type for the result, nothing is known
  after an error. Is this enough?
- It can not leave a task of `parallel`: there, the error must be a value.

## The kernel: `delim`

**Decided** (30 December, #164): in `delim { t }`, the type of `t` is pure, and the types of the free variables of
`t` are pure too. A type is pure when no function in it may use a continuation. So a continuation cannot go out of a
`delim`, nor be used in it when it comes from outside.

**To do**: the proof on paper. A continuation may still be hidden in the result, in a function `⇒`. The argument is
that nobody can call it: this needs a `delim` around a variable which is not pure.

## 1. Calling C

The design, with examples, is in [C_INTERFACE.md](C_INTERFACE.md).

**Aim.** Name a C function in PML and call it. The first example is reading a file, on Unix (with
macOS) and on Windows.

**Decided**
- No stubs, unlike OCaml: nobody writes C code between PML and the function.
- The type of the function is not written by hand: the tools of LLVM give it.
- A definition may depend on the system and on the architecture.

**What we know** (tried with clang 18)
- The code of LLVM is not enough. `read` is only `i64 (i32, ptr, i64)`: the signs, the types behind the
  pointers and `const` are lost, and a structure given by value is already cut in registers.
- clang itself knows everything: `-ast-dump=json` gives `ssize_t (int, void *, size_t)`, from the header.
- `O_RDONLY` or `errno` are macros, not functions.

**Proposed**
- Read the types with clang, from the header that is named in the PML file.
- Let the compiler write, and never show, the small C function that makes the call. clang then follows
  the rules of each system for the structures. It disappears when it is inlined, as the runtime is already
  given to LLVM with the program. The constants and `errno` are read in the same way.

**Decided** (30 December, #165): a third effect, "not deterministic", for `χ`, the functions of C, the files and the
random numbers. It is the sign `ꜝ` after an arrow: `nat ⇒ꜝ nat`. After `let a = f x`, only the type of `a` is known.
`delim` does not remove this effect. At toplevel, only a value of type `{}` may have it.

**Idea, not urgent**: hide the clock in stronger axioms of choice, so that the programs that use them have an ordinary
arrow. A rule for this: if `t : A` is not deterministic, but `∀x y∈A, x ≡ y` is proved, then the result is the same for
all the evaluations, and the effect can be removed. The element chosen in `tests/ACG1.pml` is unique; its number, and
the proof about it, are not: they must be erased from the result.

**Elementary functions** (`sin`, `exp`...). The last bit depends on the library of C: on a million values, glibc and musl
differ for 3 % of the `sin` and 10 % of the `exp`. So a function of C that gives a floating point number must have the
sign `ꜝ`. Two steps:
1. an axiom that is true for all the libraries: the result is at most 2 ulp from the exact one. The largest known errors are in
   [this study](https://homepages.loria.fr/PZimmermann/papers/glibc242.pdf). It needs a definition of the exact `sin`,
   with a series of rational numbers;
2. the functions written in PML, with the same bits everywhere, and a proof of the error. The correct rounding is possible for
   all the arguments since [2026](https://www.vinc17.net/research/papers/arith33.pdf) (it was the last problem left open
   by J.-M. Muller), but it depends on a computation that cannot be done again in PML.

**Open**
- What does the PML type say more than the C type? For `read`, the size is at most the one of the
  buffer: this is a hypothesis to prove at each call. Is it written next to the name of the function?
- The result of a C function is unknown for the proofs, and its specification is an axiom. How do we
  show in a program all the axioms of this kind? How do we test them, as for the floats?
- Memory: which PML values may be given to C, since the collector moves the blocks? A buffer outside
  of the heap, or a block that does not move during the call?
- A slow C function must not stop the collections of the other threads: is it said for each function, or
  is it the default?
- Functions that are given to C and called by it: needed for a graphical interface?
- Syntax for the choice of a system: in a file, or one file for each system with the same interface? How
  do we check the versions for the other systems on one machine?
- Must a program still be typed without clang, or without the headers?

## 2. Input, output, and waiting

**Aim.** Many sockets and few threads: a task that waits does not block a thread.

**Decided**
- One interface, and the best solution of each system behind it: `epoll` on Linux.
- Only one mechanism to wait. All the synchronisation goes through `epoll` or its equivalent, with an
  `eventfd` to wake a thread, as in [simple_httpd](https://github.com/craff/simple_httpd).
- The test is a web server that works.

**What we know**
- The equivalents: `kqueue` on macOS and BSD (a thread is woken by `EVFILT_USER`), completion ports on
  Windows (`PostQueuedCompletionStatus`).
- `epoll` and `kqueue` say that a socket is *ready*. Windows, and `io_uring` on Linux, say that an operation
  is *finished*. The common interface has to hide this difference.
- Today the threads of the runtime wait with `pthread_cond_wait`, for a task and for the collector.
- PML already has the two ways to wait. A task of `parallel` that waits keeps its stack, and the thread
  goes to another stack. `save` copies the stack down to the enclosing `delim`.
- A scheduler with continuations is a PML program of 30 lines, without any change of the language:
  [examples/scheduler.pml](examples/scheduler.pml).
- Its cost, for one wait, on one thread:

  | Frames of the task | Tasks | Time |
  |---|---|---|
  | a few | 10 | 0.09 µs |
  | a few | 1000 | 0.13 µs |
  | a few | 100000 | 0.7 µs, 440 MB in all |
  | 100 | 10 | 0.15 µs |
  | 1000 | 10 | 0.8 µs |
  | 10000 | 10 | 12 µs |

- A stack reserves 16 GB of addresses, so there are at most about 8000 of them. This is enough for
  `parallel`, not for a server.
- A continuation is written back at the same address: only the thread that made it can use it.

**Decided**: continuations or stacks may both be used. The aim is that they meet, with a scheduler in PML,
based on continuations, about which we can prove something.

**Proposed**
- Two levels, that do not have the same needs:
  1. `parallel`, for pure computations. It stays in the runtime: the stealing of tasks needs the atomic
     instructions, and its meaning is the one of `lazy`, so the proofs do not see it.
  2. The tasks that wait for the outside. Each thread has its own scheduler, in PML, with continuations.
     A task stays on its thread, as a connection does in the fast web servers. Only new tasks move.
- They meet at one point: waiting for the result of a `parallel` value is an event like the others. The
  scheduler does not block, and the end of the computation wakes it.
- For the proofs, the scheduler is an ordinary function: its argument is the list, or the stream, of what
  the system answers. All the disorder is in this argument. A theorem "for all the answers" is then a
  theorem about all the executions. For example: no task is lost, and a task that is ready is run after
  at most n other ones.
- The interface is about finished operations ("read into this buffer, then continue"). It is easy to
  write with `epoll`, and the contrary is not true.
- The idle threads wait in `epoll_wait` for a task or for a socket. The collector keeps its own
  mechanism, as it does not wait for the outside.
- As the interface is written with section 1, almost nothing is added to the runtime.

**Open**
- A continuation of PML may be used any number of times, and this must stay: Ramsey needs it. But the
  scheduler uses the one of a task exactly once. If the types say it for these ones only, the compiler can move the stack
  instead of copying it, and the two ways to wait are the same one. How do we say it: a linear type, or
  a proof?
- How do we write the waiting function without giving the continuation `out` from call to call? It is
  hidden by an effect in the types, or by a syntax?
- A bound for the number of steps is needed in the example, because nothing says that the tasks stop. A
  server has the effect `Loop`: what can we still prove?
- Must a continuation move to another thread, when one of them has too much work? The addresses in the
  stack would have to change.
- Fairness: a long computation must not delay the sockets. Do we need to interrupt it?
- Typing: a read is an effect, and its result changes. How is it written in a type? What can we prove
  about a program that never stops: that it answers each request?
- Cancellation and time limits.

## 3. Web server

**Aim.** A very efficient server for HTTP/1, 2 and 3, all in PML. It generates HTML, and CSS, inside the
language, like `chaml` in simple_httpd.

**Decided**
- The cryptography, TLS and QUIC may start with a library in C, by section 1. In the end they are in PML
  with proofs: this is where the attackers find the bugs.
- Not everything at once.

**Steps**
1. HTTP/1.1 with static files, compared to simple_httpd and nginx.
2. HTML in the language. The type ensures that the page is well formed, and that a text is escaped.
3. HTTPS and HTTP/2, with a library in C.
4. HTTP/3, with a library in C.
5. Replace the libraries, from the outside to the inside: the messages of TLS (parsers of section 5), the
   states of the protocol, QUIC, and the cryptography last.

**Proposed**
- For the cryptography in C, prefer code that is already proved: HACL\* (proved in F\*, then translated
  to C) and Fiat-Crypto (from Coq). The library of the first step is then not the weak point.
- Prove first what is read before the client is known: the parsers of the messages, and the states of TLS.

**Open**
- In PML, the time to compute must not depend on the secrets. The compiler does not promise this, and
  LLVM may break it. A type for the secrets, and a check of the machine code?
- HTML and CSS: a syntax of their own in the PML file, given by the grammars of section 5, or
  combinators?
- What do we prove first? For example: the parser accepts exactly the grammar of the standard, no file
  outside of the directory is given, a wrong request does not stop the server.

**Later: depend as little as possible on the bugs of the kernel**
- QUIC is above UDP: with HTTP/3 in PML, the kernel only moves packets, and the whole transport is
  proved. This is the first step, without any special right.
- TCP in PML needs the raw packets. A raw socket is not enough: the kernel also sees the packets, and
  closes the connections that it does not know. On Linux, the ways are a TUN interface, AF_XDP, or DPDK.
- They need rights that a web server should not have. Is what we gain worth it?

This part needs 1, 2 and 5, and the strings.

## 4. Graphical interface

The design, with examples, is in [GRAPHIC_TOOLKIT.md](GRAPHIC_TOOLKIT.md).

**Aim.** A toolkit of PML, with the proofs from the beginning. The goal is
[CamlSurf](https://github.com/craff/CamlSurf) with a graphical interface to define the polynomials,
and a proof that the file and the interface always correspond.

**Decided**
- A new toolkit, and not the interface of an existing one.

**Proposed**
- The document is a value. What is shown is a function of it, and an action of the user is a function
  from a document to a document. "The file and the interface correspond" is then a theorem about two
  functions: reading what is written gives the same document, and each action keeps it valid.
- Everything is drawn with the graphics card, which CamlSurf needs anyway.

**Open**
- What do we use to open a window and to draw: OpenGL, which is deprecated on macOS, Vulkan, or
  WebGPU? A small library for the windows, or the functions of each system?
- Text is the difficult part: fonts, shaping, writing from right to left, input methods. Which part in PML?
- Accessibility: a toolkit that draws everything by itself is invisible for a screen reader.
- If the user changes the file by hand, do we keep its comments and its layout? This changes what
  "correspond" means.
- Layout: which properties do we want to prove? No text is cut, no button is outside of the window?
- Is the loop of the events the one of section 2?

## 5. Parsers

**Aim.** Grammars in the PML file, as in [pacomb](https://github.com/craff/pacomb), and a proof that
the parser and the printer agree.

**Decided**
- The rules are written in BNF in the PML file: there is no separate language and no other tool.
- They are compiled to combinators that use continuations.
- At least one direction is proved.
- A grammar is a value of PML: the BNF, with actions that are functions of PML and give the syntax tree.
  So a program can analyse it, make the parser when it runs (as pacomb does), and make other things from
  it, such as a printer.
- Nothing is proved about grammars for now. This part may go far.

**Proposed**
- An action may come with its inverse: a function that gives back the parts of a value, or says that it
  does not come from this rule. The printer is then made from the grammar without metaprogramming. A
  draft of such a type is on the branch `draft/grammars` (`drafts/grammars.pml`): PML accepts the
  parser and the printer, for a grammar with one recursive name.
- With all the ways to read a text, "what is printed can be read again as the same value" is true even
  for an ambiguous grammar. That there is only one way is another question, about the BNF alone.
- To compile a grammar that is not extensible, the compiler already evaluates the constants, but it
  stops at a function with free variables, which is what a combinator is. Accepting them would build
  the combinators in the executable. To also remove the calls between them needs more: a real
  evaluation of the parser on a known grammar.
- The direction to prove first is "reading what is printed gives the same value". The other one is false
  in general, as the spaces and the useless parentheses are lost.
- The printer comes from the same grammar. Otherwise each language needs its own proof.

**Open**
- Left recursion: pacomb accepts it. How do we prove that the parser terminates?
- Ambiguous grammars: refused, or a priority? The proof needs that what is printed is read in only one
  way.
- Metaprogramming: do we want it in PML, for the printers and the compilation of the grammars, or are the
  inverse functions and the evaluation of the constants enough?
- Several names that call each other, with values of different types: how do we write the type of such a
  grammar?
- A good printer also chooses the spaces and the ends of lines. Where are they in the grammar?
- Can the actions of a grammar have effects, or read the context?
- Do we read bytes, or characters in UTF-8? The answer is the same as for the strings.
- Can a grammar change the syntax of PML itself, for example for HTML in section 3?

This part is also the first step to write PML in PML.

## 6. Interface files

**Aim.** A file that gives the signature of the structure of another file, and serves as its documentation.

**What we know**
- The compiled file (`.pmi`) already contains all the types, but nobody can read it.
- A definition is already open or closed, so a file partly decides what the others see.
- It becomes important now that `lib` grows: all the names of all the files are in the same space. A type `drawn` of
  `lib/card.pml` hid the function `drawn` of `lib/control.pml`, and the error was in a third file. Before, a local `add`
  hid `+`, and a `length_of` was written twice. Most of the names of a file are only steps, that no other file needs.

**Proposed**, for `lib/card.pml` with the signature `lib/card.pmlintf`
- First, the compiler writes the interface: the types and the statements in the order of the file, with the
  comments that are just before them, and without the proofs. This is enough for a documentation, and
  it is never late.
- Then, an interface may be written by hand, and the compiler checks the file against it. What is not in
  the interface is hidden. A file without signature shows everything, as today, so `lib` changes one file at a time.
- The names that are hidden do not exist for the others: they cannot hide a name, and a change in them does not check the
  other files again, when the signature is the same.
- The compiler still sees everything (it compiles the whole program), so nothing is slower.

**Open**
- Do we want both, or only one of them?
- Is a type abstract if the interface does not define it? In a proof, the others then only know the laws
  that are given. Can a definition be visible for the proofs and hidden for the programs, or the contrary?
- May an interface give a more general, or a less precise, type than the file?
- If a file depends only on the interface of another one, it does not have to be compiled again when a
  proof changes. How does it work with the compiler, which specialises the functions of `lib`?
- One interface for several files, for example one for each system (section 1)?
- The documentation: plain text, or HTML with links?

## 7. PML written and proved in PML

**Aim.** The bootstrap: PML compiles itself. Then a proof of PML in PML.

**Decided**
- The bootstrap comes first, the proof after it.

**Proposed**
- One part at a time, from the outside: the parser (section 5), the backend, and the kernel last. A program
  in PML may call the parts in OCaml that remain, or read a file written by them, so each part is used
  at once.
- To compare the two versions, both give the same `.pmi` and the same `.ll` for all the files of `lib`.
- What is proved first is small and useful alone: the size-change criterion, the order of the ordinals,
  the unification. Then a pass of the compiler keeps the meaning of a program.

**Open**
- What does "a proof of PML" say? The compiler keeps the meaning (as CompCert), the kernel only accepts what
  the rules allow, or the rules are consistent? By Gödel, the last one needs a stronger axiom, or a
  smaller language.
- The pool of the kernel uses maps that are persistent, and mutable tables: what replaces them?
- How long may PML take to check itself? `lib` needs 80 s now.

**What the bootstrap needs**, from the 24 000 lines of the compiler in OCaml. The first four are not written
anywhere else.

- **State that is shared.** The compiler has about 600 uses of hash tables, 670 of references, and it undoes the
  unification when a proof fails (`timed`). PML has no reference: an array is only changed in place when nobody else
  uses it. Proposed: a variable of unification is an index in one array, with a journal to go back, and this
  state is an argument of the functions. The question is how heavy the code becomes; if it is too heavy, a
  small syntax for an argument that is passed and returned everywhere, or real references.
- **Bound variables.** `bindlib` uses functions inside of the terms, which the inductive types of PML
  refuse (the type would appear at the left of an arrow). Proposed: numbers instead of names, and a library that
  proves the substitution once.
- **Tables.** Persistent maps and sets, and hash tables, for any type of keys: an order or a hash function
  as argument (implicit, section 12).
- **`.pmi` files with a known format.** Today they are written with `Marshal`, which only OCaml can read. A format
  that both compilers read is needed to replace one part at a time, and to compare.
- Text: strings that grow, conversions with the numbers, messages with positions, a library to print
  terms on several lines.
- The system: arguments of the command, date of a file, files of a directory, start `clang` and wait for it, exit
  code (sections 1 and 2).
- The language: deep pattern matching first (the compiler is made of it), then `try … with …`, overloaded infixes,
  qualified names, and types hidden by an interface (sections 6 and 12).
- A program of 24 000 lines: the time to check it, and to compile it. Everything is compiled at once today,
  so a change in one function costs the whole program. Measure with a generated program before the choice.
- Functions without a proof that they stop, since a check may loop. They exist already.
- How to start without OCaml: the `.ll` file of the compiler, kept for each version. The compilation for another
  system gives the other ones.

**Decided** (30 December)
- `lib` gets the equivalent of `bindlib`. `tests/hoas.pml` is a first try, with functions in the terms and a
  parameter `v` for the variables, so that the type is accepted.
- The exercise for it: system F, with the proof of Girard that the reduction always stops, and the proof that it
  keeps the type.
- `lib` also gets the tables, and the shared state with a journal, as `timed`.
- The `.pmi` files are read and written by functions, by hand or by some generated code. Keep it simple.
- The size-change criterion may be the first step of the bootstrap.

**Proposed**: an exercise before the bootstrap, useful alone, of 500 to 1 000 lines: the size-change criterion, with
the same input and output as the one in OCaml. It uses tables, text and files, and would show what is
missing.

## 8. In the browser

**Aim.** The programs of PML run in a browser. This comes after the graphical interface, but it limits the
choices for the toolkit.

**What we know**
- LLVM compiles to WebAssembly. The browser gives memory shared by threads, and calls that do not use the
  stack, which `musttail` needs.
- A program can not read its own stack. PML does it twice: the collector looks for the roots there,
  and `save` copies it. This is the difficult part.
- The proposal to change of stack in WebAssembly is not finished, and its continuations are used only
  once: enough for a scheduler, not for Ramsey.
- The collector of WebAssembly is for languages that do not use the memory by themselves. LLVM does not
  give it.

**Proposed**
- On this target only, the roots and what `save` copies are kept in a second stack, in the memory of the
  program. The rest of the runtime is the same.
- The toolkit draws with WebGPU: it is in the browsers, and there are libraries in C with the same
  functions for the other systems.

**Open**
- What does the second stack cost?
- With the continuations in the memory, could the compiler translate the functions that may be captured
  to a style that gives them their continuation, as the effects are in the types?
- Text in the browser: the one of the toolkit, or the one of the browser?

## 9. Optimisation from a measured run

**Aim.** Run the program once with counters, then compile it again with what was seen.

**What we know**
- LLVM already does it for the branches, the inlining and the order of the code (`-fprofile-generate`, then
  `-fprofile-use`). It works on the code of LLVM, so almost nothing has to be written in PML.

**Proposed**
1. Two options that give this to clang, and a measure on the benchmarks.
2. Then what only PML knows: how often a value is evaluated twice, a block is in the minor heap, or an
   update copies.

**The level of optimisation (`-O`).** Today it is given to clang and LLVM, and PML itself only looks at it for the
recursive calls that are inlined. It has to control what PML does:

| Level | Copies of the functions | Unrolling of the recursive functions |
|---|---|---|
| `-O0` | none: the program is compiled quickly | none |
| `-O1` | the operations on arrays and integers | none |
| `-O2` (default) | and the functions of higher order, and the polymorphic ones, up to a size | the small functions, a few times |
| `-O3` | the same with larger limits | the same with larger limits |

- A polymorphic function has one copy for each *representation* of its arguments (a value, or one of the types of integers and
  floats), and not for each type. So there are at most as many copies as representations that are really used.
- Two parts of the program that use the same copy still share their flow. A copy for each use is better for the updates in
  place, but larger: for the small functions only (`some`, `map`).
- A level never changes the result of a program, but it can change which updates are in place. An error "this cannot be in place"
  that depends on the level would be a bad surprise: the copies needed for these updates are made at all the levels.
- To choose the limits: the time of all the benchmarks, the size of the code, and the time of the compilation, for each level.

**Dead blocks of the minor heap.** When a block is not used any more, and is in the minor heap, the next
allocation of the same size could take it. The analysis of the updates already knows when a block is dead.
The test is a comparison of addresses.
- An allocation in the minor heap is already an addition and a comparison. So the gain is not there, but in
  fewer collections, and in memory that is already in the cache.
- A block of the major heap can not be used so simply: it would point to young blocks.
- **Proposed**: count first, in a measured run, how often the test would be true, and only then write it.

**Open**
- Is the file of the counters kept with the program, as the compilation must not depend on the machine?

## 10. Giving PML to others

**Aim.** Distribute PML. It needs a very clean library, because it can not change after that.

**Proposed**
- First a version 0.x, that says that `lib` may still change. The first users find what is not clear,
  and this is the last time when it can be repaired.
- What is needed before: `lib` clean (TODO, 1), one documentation of `lib` made by the compiler (section 6), an
  installation in one command (`opam`, with clang), error messages that a beginner understands, and a short
  tutorial.
- A list of all the axioms of `lib`, each one with its random test. An axiom that is false is worse than a
  bug: it proves everything.

**Open**
- Is `lib` in one block, or in modules with their own version?
- How are other libraries found and installed?

## 11. Proofs made by an AI

**Aim.** Programs and their proofs are written in the same language, with no tactics. This seems to be good for an
AI: can we show it?

**What we know**, from the proofs of `lib`
- What helps: a proof has the form of the program, the errors show the equation that is missing, and the facts are
  carried by the types.
- What is hard: the automatic proof is difficult to foresee. A value without a name may stop it, or make it ten
  times slower. A beginner has no way to know it.

**Proposed, for the automatic proof**
- The kernel gives a name to the arguments that are not values, when their type says that they are total (done, #281: the library is checked in 232 s instead of 371 s).
- When a proof fails, the message says which terms were not looked at, and why: "`f x` is not a value: give it a name
  with `let`".
- When a proof succeeds slowly, the warning gives the equation that was missing.

**Proposed, a test against other systems** (Lean, Rocq), that can also be an argument for PML
- A new AI does it, with no memory of this project, and only the documents of each system. The one that wrote
  `lib` knows PML too well.
- The problems are new: small programs with an unusual specification, written for the test, so that no solution was
  learned. Somebody who does not work on PML should write a part of them.
- No library in any system: only the definitions of the problem.
- The statements are written in English first. A person checks that the ones of the three systems say the same thing.
- All is fixed before the first run: the problems, the number of runs, the limit of time. Everything is published,
  with what PML loses.
- Measures: proofs that are finished, number of calls to the system, size of the proof, time.

**What stays unfair**, and must be said
- An AI has read thousands of proofs in Lean and Rocq, and none in PML: this is against PML.
- We choose problems about programs, where PML is good: this is for PML. Some problems of pure mathematics should be
  in the list.
- Without libraries, Lean and Rocq lose their greatest quality.

## 12. Syntax

**Aim.** Shorter programs and statements. These are translations: the kernel does not change.

**Decided**
- **Overloaded infix symbols**, as in CAzf: the grammar keeps all the meanings (`merge` of pacomb), and typing
  chooses. No choice may be left when we reason about the equality, so before the terms enter the pool.
- **Patterns inside patterns.** When something is ambiguous, a clear error asks for a type, and the translation
  to `case` uses the types that are given.
- **Quantifiers added by the compiler**: a variable that is free in a signature is quantified.

**What we know**
- With polymorphic variants, a branch for all the other cases (`_`) prevents the inference: nothing says what the other
  constructors are.
- A pattern that is translated to `case` before the proofs gives small steps, that the automatic proof
  already follows.

**Proposed**
- Translate the patterns before typing, when the type of the value is known: from an annotation, or from the
  constructors that are named when there is no `_`. The proofs then see only `case`, and nothing is added to the kernel.
  The compiler can put the tests together again, as it does for the machine integers.
- `_` needs a known type. The error names the value, and gives the constructors that were seen.
- The order of the tests is the one that is written. A proof about a pattern has the same cases as the program,
  so the translation has to be simple and fixed: no clever choice of the order.
- For the infix symbols: the meaning is chosen with the types of the arguments only, not with the type of the
  result. It is then known when the arguments are typed, and before any equality about this term.

**Proposed, from what was written for `lib`**, the most useful first
1. **Implicit arguments** (decided). The hypotheses: `use leq_trans64 a b c {} {}` becomes `use leq_trans64 a b c`, and an
   error names the condition. The dictionaries, as type classes: `ix : indexes⟨i⟩` is given everywhere in `lib`. This is
   the same question as the infix symbols: `x ≤ y` for all the types of indices.
2. **Names in modules**: `Array.get`, `U8.leq`, and not `array_get`, `u8_leq_law`. This has to be decided before
   `lib` is fixed.
3. **`try … with … finally …`** (done, #158 and #167) for `delim { catch (fun fail { … }) (fun reason { … }) }`.
4. (decided) `else if` without braces, a copy of a record with one other field, `¬ p` for `p ≡ false`, several conditions without
   parentheses (`{} | p | q | r`), and `5` for `5u64` when the type is known.
5. Fewer reserved words: `set`, `from` or `open` are good names for variables.

**Open**
- The hypotheses that are added: what happens when the user wants to give one of them, or to name it?
- The free variables of a signature: `∀` in front of everything, or `∃` for the ones that appear only in the result?
  The sorts (`ο`, `τ`, `ι`) have to be found too.
- What does an error show in a proof, the pattern or the `case`?
- Can a hypothesis in a type contain an overloaded symbol, whose meaning depends on a type that is not known yet?

## 13. Indentation and lines of 80 columns

**Aim.** `pml --format file.pml` indents the code and cuts the lines at 80 columns (the files of `lib` go up to 150 today).
An editor can use it too.

**Decided.** There are rules, and the tool makes sure that a file follows them. A file that already does is not changed: where
the rules leave a choice, as the place where a line is cut, the choice of the user is kept.

**Proposed**: written in PML, and proved
- The program works on the tokens with their comments, and only chooses the spaces and the ends of lines between them. This is
  what makes the proof simple: `tokens (format s) ≡ tokens s`. So the program, its proofs and its comments are the same, and
  nobody has to trust the tool.
- With `good : str ⇒ bool` for the rules, the two other laws are `good (format s)` and `good s ⇒ format s ≡ s`. So
  `format (format s) ≡ format s`. `good` is the definition of the rules: it has to be short and easy to read, and
  `pml --check-format` is this function alone, for the CI.
- A line of more than 80 columns is good only if there is no place to cut it: a long string, or an address in a comment.
- Only the lines that break a rule change, so a diff stays small.
- Where to cut: the algorithm of Wadler or Oppen on a document with groups, which needs the tree of the program. It can be
  the one of the parser in PML (section 5), or only the brackets, `→`, `;`, `,` and the operators, which are in the tokens. The
  second one is possible now, also for a file with an error.
- It is a good first part of section 7: the lexer of PML in PML, with a use at once.

**Open**
- The rules: 2 spaces for each level, `{` at the end of a line, what else? A first list can come from the files of `lib`.
- The comments of more than 80 columns: cut between words, or kept?

## 14. The book

**Aim.** `book/` covers all the language and all the libraries.

**What we know**
- The first part is a tutorial whose programs are checked (basics, subtyping, dependent types, solutions), with a description
  of the language. `advanced.tex` has only begun, the second part (theory) is a draft, and the third one (implementation)
  is empty.
- Nothing in it describes the libraries, the effects (`⇒ꜝ`, `delim`, errors), the machine integers and floats, the arrays, the
  interface with C, the tasks, or the graphical interface.

**Proposed**
- All the programs of the book are in files that the tests check, as today, so the book is never wrong.
- One chapter for each group of `lib`: what it is for, an example, a proof with its laws. The list of the names and of the types comes
  from the interface files (section 6): it is written by the compiler, and never late.
- A program checks that each keyword of the parser and each file of `lib` is in the book: the CI says what is missing.

## Order

```
calling C ──► input and output ──► web server
    │                                  ▲
    └───────► graphical interface      │
                     ▲                 │
strings ──► parsers ─┴─────────────────┘
```

**Decided**: the bootstrap is the last one.

**Proposed**: calling C and the parsers first. They do not depend on each other, and all the rest
needs one of them. The distribution needs section 6. The browser comes after the graphical interface.
