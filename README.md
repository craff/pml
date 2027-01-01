The PML₂ programming language and proof assistant
=================================================

The PML₂ language provides a uniform environment for programming, and for
proving properties of programs in an ML-like setting.  The language is
Curry-style and call-by-value, it provides a control operator (interpreted in
terms of classical logic), it supports general recursion and a very general
form of (implicit, non-coercive) subtyping. In the system, equational
properties of programs are expressed using two new type formers, and they are
proved by constructing terminating programs. Although proofs rely heavily on
equational reasoning, equalities are exclusively managed by the type-checker.
This means that the user only has to choose which equality to use, and not
where to use it, as is usually done in mathematical proofs. In the system,
writing proofs mostly amounts to applying lemmas (possibly recursive function
calls), and to perform case analyses (pattern matchings).

Related documents and prototypes:
 - https://doi.org/10.4230/LIPIcs.TYPES.2017.4 (introductory paper),
 - https://tel.archives-ouvertes.fr/tel-01682908 (R. Lepigre's PhD thesis),
 - https://doi.org/10.1007/978-3-662-49498-1_19 (paper related to the model),
 - https://doi.org/10.1145/3285955 (paper related to subtyping),
 - https://github.com/rlepigre/subml (the SubML language).

Dependencies and compilation
----------------------------

PML₂ requiere a Unix-like system. It should work well on Linux as well as on
MacOS. It might also be possible to make it work on Windows with Cygwyn or
with "bash on Windows").

List of dependencies:
 - GNU make,
 - OCaml (at least 4.11, required by pacomb) with Opam,
 - dune (at least 2.7, required by pacomb),
 - bindlib 6.x (https://github.com/rlepigre/ocaml-bindlib),
 - pacomb 1.4.4 (https://github.com/craff/pacomb).

Using Opam, a suitable OCaml environment can be setup as follows.
```bash
opam switch create pml 4.14.1
eval $(opam env --switch=pml)
opam install dune bindlib.6.0.0 pacomb.1.4.4
```

To compile PML₂, just run the command `make bin` in the source directory. The
program can then be run on files with the `.pml` extension using the command
`dune exec -- pml file.pml` (use `dune exec -- pml --help` for more
informations). Note that `make` alone also checks the library, the tests and
the examples of the book.

```bash
make bin
make tests     # optionally check the library, the examples and the tests.
sudo make install   # optionally install the program and its library.
```

The installation only copies files: it needs neither Opam nor dune, and `make bin lib` must be run before. The
files go in `/usr/local/bin` and `/usr/local/lib/pml`; `make install PREFIX=$HOME/.local` chooses another directory,
and `make uninstall` with the same `PREFIX` removes them. Then `include lib.list` works in any directory. The
variable `PML_PATH` gives other directories that contain a `lib`, before this one.
The option `--axioms` prints the axioms that each value of a file uses, directly or not: the laws of the
machine integers, of the arrays and of the floating point numbers are axioms.

A program can be compiled to an executable with `pml -c main.pml -o main.exe`
(or `-o main.ll` to see the LLVM code). This requires LLVM, version 16 or more, on
x86-64 or ARM 64 bits: `clang`, `opt`, `llc` and `llvm-link` are called with `-O2`, or
with one of the options `-O0` to `-O3` of `pml`.

The option `--target` compiles for another system: `aarch64-macos`, `x86_64-freebsd`,
`x86_64-windows-gnu`,
`aarch64-linux-gnu`, `x86_64-linux-musl` (which depends on no library)... The headers and the
libraries of these systems come from [zig](https://ziglang.org), which must be installed; its command
may be given with `--zig`, for example `--zig "python3 -m ziglang"` after `pip install ziglang`.

Annotations check that the compiler produces the expected code. They never change the result, but
the program is refused if one of them is false:

- `#tail f x`: this call is a tail call;
- `x :: #tailcons f y`: the same, under constructors. The type of `f` must forbid the
  continuations (`⇒` or `⇏`);
- `val rec #loop f : …`: all the calls of `f` in its own code are jumps;
- `fun #erased x { … }`, `let #erased x = …;`, `case #erased x { … }`: this argument, this
  variable or this case analysis is only for the proofs;
- `#const f x`: this value is computed by the compiler.

Effects
-------

The arrow of a function says what a call may do:

| Arrow | Loops | Uses continuations |
|-------|-------|--------------------|
| `⇒`   |       |                    |
| `⇏`   | yes   |                    |
| `→`   |       | yes                |
| `↛`   | yes   | yes                |

With the sign `ꜝ` (or `!`), for example `nat ⇒ꜝ nat`, the function is also not deterministic: two calls with the
same argument may give two results. This is for the axiom of choice (`χ`), and later for files or random
numbers. Such a function `f` proves nothing on `f x`: after `let a = f x;`, only the type of `a` is known.
There are also `lazyꜝ⟨a⟩` and `parallelꜝ⟨a⟩`. At toplevel, only a value of type `{}` may use these
functions. `delim` removes the effect of the continuations, but not this one.

Functions of C
--------------

A function of C is declared with its type in PML, and with the name of its header (or several ones: `"fcntl.h errno.h"`):

```
extern "stdlib.h" val abs : int32 ⇒ int32
extern "math.h"   val power : float64 ⇒ float64 ⇒ꜝ float64 = pow
extern "limits.h" val int_max : {} ⇒ int32 = "INT_MAX"
extern "stdio.h"  type file = "FILE *"
extern "stdio.h"  val close_file : file ⇒ꜝ int32 = fclose
```

- The header may also be a file next to the modules, written for the program: `extern "lib/window_windows.h"`. It is searched
  after the ones of the system, in the current directory and then in the library.
- When the program is compiled, clang checks that this type is the one of the header. The arguments of type `{}`, and
  the proofs, are not given to C.
- A string after `=` is an expression of C, which can use the names of the arguments. It is also checked by clang, which
  refuses the implicit conversions that lose something:

  ```
  extern "string.h" val length_from : ∀t∈array⟨uint64,uint8⟩, ∀p∈uint64, uint64 = "strlen(t + p)"
  ```
- The program knows nothing on the values of a type of C, such as `file`: they are only given by C, and given to C.
- With `⇒`, the function always gives the same result for the same arguments: this is an axiom, listed by `--axioms`. It
  is refused for the floating point results, whose last bits depend on the library.
- An array is given to C as the address of its first element: `array⟨uint64,uint8⟩` for `const char *`. If C may change
  it, it must be in the result, in a field with the name of the argument. This is an update in place: the program is
  refused if the old array is read after the call.

  ```
  extern "stdio.h" val c_read : ∀t∈array⟨uint64,uint8⟩, uint64 ⇒ uint64 ⇒ file ⇒ꜝ
      { t : array⟨uint64,uint8⟩ ; result : uint64 } = fread
  ```
- The type may say more than the one of C, for example that a result is not larger than an argument. All of it is an axiom.
- `pml file.pml` checks such a program, but does not evaluate it: it must be compiled.

Definitions may depend on the system (`linux`, `macos`, `freebsd`, `windows`, `unix`) and on the processor (`x86_64`,
`aarch64`). They follow the option `--target`. The other ones are parsed, but not checked:

```
#if windows
  …
#elif macos || freebsd
  …
#else
  …
#endif
```

Organization of the repository
------------------------------

This folder contains files related to the PML project.

The source files can be found in the following folders:
 - `src/util` contains a set of libraries not directly related to PML,
 - `src/parser` contains a low level AST of the language and the parser,
 - `src/kernel` contains the core of PML (type checking, equivalence, AST...),
 - `src/pml.ml` is the main program.

Other directories:
 - `editors` contains PML modes for editors (vim and emacs only),
 - `lib` contains the PML standard library (very small),
 - `test` contains most of our examples of PML programs,

The directories `tmp` and `attic` are not relevant as the contain files used
for debugging the newest features including termination checking and old code
that we want to keep somewhere.

Support for the Vim (or Neovim) editor
--------------------------------------

After installing PML (with `make install`), you will need to add the
following lines to you `.vimrc` file (if they are not already present).
```vim
" PML stuff
let g:opamshare = substitute(system('opam config var share'),'\n$','','''')
execute "set rtp+=" . g:opamshare . "/pml/vim"
```

Note that it may be necessary for these lines to appear before the
following line.
```vim
filetype plugin indent on
```

Support for the Emacs editor
----------------------------

After installing PML (with `make install`), you will need to add the
following lines to you `.emacs` file.
```elisp
;; PML stuff
(load "pml-mode")
```

Where to start in the code
--------------------------

My advice to start looking at the code would be to take a look at the three
different abstract syntax representations.
 - The main abstract syntax is implemented as a GADT in `src/kernel/ast.ml`,
 - The abstract syntax after parsing can be found in `src/parser/raw.ml`,
   together with the first level of type checking (sorting),
 - The graph representation of terms for the decision of equivalence can be
   found in `src/kernel/pool.ml`, and the decision procedure in
   `src/kernel/equiv.ml`.

The implementation of type checking can be found in `src/kernel/typing.ml`,
and the function for comparing expressions (including the unification
functions) are in `src/kernel/compare.ml`.
