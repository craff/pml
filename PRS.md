# PRs to review

In this order. Each one only shows its own changes, compared to its base.

The reviews are made by an independent agent: ✅ you can merge, 👀 look at the point below before you merge, ❌ I correct it first. Without a mark, it is not reviewed yet.

| | PR | Review | Title | Base | Lines |
|---|---|---|---|---|---|
| 1 | [#111](https://github.com/craff/pml/pull/111) | ✅ merge | A lazy value may be applied without force | `master` | +18 −2 |
| 2 | [#120](https://github.com/craff/pml/pull/120) | ✅ merge | Échec d'une preuve : ne pas refaire la recherche pour tous les types des arguments | `master` | +36 −1 |
| 3 | [#128](https://github.com/craff/pml/pull/128) | ✅ merge | Reconnaître une définition fermée lue dans plusieurs fichiers | `master` | +26 −6 |
| 4 | [#129](https://github.com/craff/pml/pull/129) | ✅ merge | Afficher le temps de compilation de chaque fichier | `master` | +12 −3 |
| 5 | [#130](https://github.com/craff/pml/pull/130) | ✅ merge | Compiler plusieurs fichiers en même temps (-j) | `master` | +112 −4 |
| 6 | [#131](https://github.com/craff/pml/pull/131) | ✅ merge | Avertissement pour les preuves automatiques lentes | `master` | +33 −10 |
| 7 | [#133](https://github.com/craff/pml/pull/133) | ✅ merge | Exemple : un scheduler écrit avec des continuations | `master` | +36 −0 |
| 8 | [#140](https://github.com/craff/pml/pull/140) | ✅ merge | Timed: the rollback does not use the stack | `master` | +8 −8 |
| 9 | [#146](https://github.com/craff/pml/pull/146) | 👀 look first | check u for t: the same term everywhere, and u is total | `master` | +25 −6 |
| 10 | [#147](https://github.com/craff/pml/pull/147) | 👀 look first | try_eval: not for a term which reads the clock | `master` | +51 −17 |
| 11 | [#159](https://github.com/craff/pml/pull/159) | 👀 look first | Unification: do not forget the condition that contains the variable | `master` | +8 −24 |
| 12 | [#162](https://github.com/craff/pml/pull/162) | 👀 look first | Recursive types which are not monotone: three proofs of false | `master` | +99 −25 |
| 13 | [#164](https://github.com/craff/pml/pull/164) | 👀 look first | delim: the free variables must have a pure type (proof of false) | `master` | +51 −35 |
| 14 | [#166](https://github.com/craff/pml/pull/166) | ✅ merge | Effects: a new constraint does not remove the other ones | `master` | +1 −1 |
| 15 | [#39](https://github.com/craff/pml/pull/39) | ✅ merge | update r t : écrire dans l'ancien enregistrement | `master` | +314 −66 |
| 16 | [#41](https://github.com/craff/pml/pull/41) | ✅ merge | Compile l'axiome du choix | `compiler/update` (#39) | +656 −39 |
| 17 | [#43](https://github.com/craff/pml/pull/43) | ✅ merge | Efface les preuves du code compilé | `compiler/clock` (#41) | +189 −41 |
| 18 | [#44](https://github.com/craff/pml/pull/44) | ✅ merge | Efface les appels sans effet dont le résultat ne sert pas | `compiler/erase` (#43) | +154 −11 |
| 19 | [#46](https://github.com/craff/pml/pull/46) | ✅ merge | Entiers machine : uint64 dans le noyau et l'interprète | `compiler/pure-calls` (#44) | +635 −19 |
| 20 | [#47](https://github.com/craff/pml/pull/47) | ✅ merge | Compiler uint64 | `int/uint64` (#46) | +236 −36 |
| 21 | [#48](https://github.com/craff/pml/pull/48) | ✅ merge | Tailles et numéro du constructeur dans l'entête | `compiler/uint64` (#47) | +106 −126 |
| 22 | [#49](https://github.com/craff/pml/pull/49) | ✅ merge | Champs bruts pour les entiers machine | `compiler/header` (#48) | +333 −66 |
| 23 | [#50](https://github.com/craff/pml/pull/50) | ✅ merge | Arguments et résultats bruts pour les entiers machine | `compiler/raw-fields` (#49) | +260 −97 |
| 24 | [#51](https://github.com/craff/pml/pull/51) | ✅ merge | Entiers bruts dans le code polymorphe : deux registres et un masque | `compiler/raw-args` (#50) | +624 −238 |
| 25 | [#52](https://github.com/craff/pml/pull/52) | ✅ merge | Entiers machine de 8 à 64 bits, signés et non signés | `compiler/mixed` (#51) | +596 −76 |
| 26 | [#53](https://github.com/craff/pml/pull/53) | 👀 look first | Petits champs dans l'entête des blocs | `int/sizes` (#52) | +351 −71 |
| 27 | [#54](https://github.com/craff/pml/pull/54) | ✅ merge | repr dans l'entête pour les listes et les arbres polymorphes | `compiler/small-fields` (#53) | +393 −99 |
| 28 | [#55](https://github.com/craff/pml/pull/55) | ✅ merge | Tableaux dans le noyau et l'interprète | `compiler/repr` (#54) | +442 −22 |
| 29 | [#56](https://github.com/craff/pml/pull/56) |  | Compilation des tableaux | `int/arrays` (#55) | +929 −16 |
| 30 | [#57](https://github.com/craff/pml/pull/57) |  | Recherche dichotomique et maximum dans les tableaux, prouvés | `compiler/arrays` (#56) | +518 −0 |
| 31 | [#58](https://github.com/craff/pml/pull/58) |  | Type des index en paramètre des tableaux | `examples/arrays` (#57) | +711 −260 |
| 32 | [#59](https://github.com/craff/pml/pull/59) |  | Continuation appelée par une fonction qui n'alloue pas | `int/array-index` (#58) | +8 −1 |
| 33 | [#60](https://github.com/craff/pml/pull/60) |  | Adresses de champs gardées pendant un appel | `fix/restore-allocation` (#59) | +91 −17 |
| 34 | [#61](https://github.com/craff/pml/pull/61) |  | Mise à jour des tableaux en place | `fix/derived-addresses` (#60) | +165 −30 |
| 35 | [#62](https://github.com/craff/pml/pull/62) |  | Tri stable des tableaux, prouvé | `compiler/array-update` (#61) | +1531 −56 |
| 36 | [#63](https://github.com/craff/pml/pull/63) |  | Échec d'une preuve en temps exponentiel | `examples/array-sort` (#62) | +37 −6 |
| 37 | [#64](https://github.com/craff/pml/pull/64) |  | Charge des threads d'un programme, avec le nom des tâches | `examples/array-sort` (#62) | +169 −13 |
| 38 | [#65](https://github.com/craff/pml/pull/65) |  | Benchmarks : fold et tri fusion parallèles | `bench/trace` (#64) | +206 −0 |
| 39 | [#66](https://github.com/craff/pml/pull/66) |  | Les tas mineurs de tous les threads tiennent dans le cache partagé | `bench/parallel-sort` (#65) | +18 −1 |
| 40 | [#67](https://github.com/craff/pml/pull/67) |  | Les gros tableaux sont alloués dans le tas majeur | `gc/shared-cache` (#66) | +88 −8 |
| 41 | [#68](https://github.com/craff/pml/pull/68) |  | Retirer les copies de variables inutiles | `gc/big-arrays` (#67) | +1 −0 |
| 42 | [#70](https://github.com/craff/pml/pull/70) |  | Littéraux pour les caractères et les chaînes | `compiler/unused-copies` (#68) | +247 −15 |
| 43 | [#71](https://github.com/craff/pml/pull/71) |  | Tableaux remplis après leur création : concat et sub en PML | `lib/strings` (#70) | +441 −23 |
| 44 | [#72](https://github.com/craff/pml/pull/72) |  | Écrire dans un tableau sans test à chaque tour | `lib/array-new` (#71) | +325 −22 |
| 45 | [#73](https://github.com/craff/pml/pull/73) |  | Vectoriser les boucles sur les tableaux | `compiler/resolve` (#72) | +5 −1 |
| 46 | [#74](https://github.com/craff/pml/pull/74) |  | Copier dans un tableau existant : array_blit | `compiler/vectorize` (#73) | +56 −32 |
| 47 | [#75](https://github.com/craff/pml/pull/75) |  | Une case écrite plusieurs fois n'est qu'une fois dans la liste du GC mineur | `lib/array-blit` (#74) | +91 −5 |
| 48 | [#76](https://github.com/craff/pml/pull/76) |  | Pas de recherche de cycle à l'ajout d'un tableau littéral | `gc/written-fields` (#75) | +16 −9 |
| 49 | [#77](https://github.com/craff/pml/pull/77) |  | Fusion de deux tableaux dans un tableau non initialisé | `kernel/array-cycle` (#76) | +149 −19 |
| 50 | [#79](https://github.com/craff/pml/pull/79) |  | Morceaux de tableaux, modifiables séparément | `bench/merge-new` (#77) | +600 −116 |
| 51 | [#80](https://github.com/craff/pml/pull/80) |  | Mises à jour en place dans une tâche | `lib/array-split` (#79) | +133 −12 |
| 52 | [#81](https://github.com/craff/pml/pull/81) |  | Fusion parallèle de tableaux | `compiler/task-update` (#80) | +230 −8 |
| 53 | [#82](https://github.com/craff/pml/pull/82) |  | Ne pas passer les arguments inutilisés | `bench/parallel-merge` (#81) | +49 −5 |
| 54 | [#85](https://github.com/craff/pml/pull/85) |  | Note sur la variance | `compiler/unused-args` (#82) | +15 −0 |
| 55 | [#87](https://github.com/craff/pml/pull/87) |  | Découpage de compile.ml et de runtime.c | `doc/variance` (#85) | +4883 −4864 |
| 56 | [#88](https://github.com/craff/pml/pull/88) |  | GC mineur : promouvoir tout de suite quand beaucoup de blocs survivent | `compiler/split` (#87) | +61 −12 |
| 57 | [#89](https://github.com/craff/pml/pull/89) |  | Benchmarks : tri fusion de listes en place | `gc/promote-early` (#88) | +170 −0 |
| 58 | [#90](https://github.com/craff/pml/pull/90) |  | Benchmarks : tri de listes comparé à OCaml | `bench/sort-in-place` (#89) | +164 −0 |
| 59 | [#91](https://github.com/craff/pml/pull/91) |  | Mise à jour d'un bloc du tas mineur d'un autre thread | `bench/list-sort` (#90) | +10 −2 |
| 60 | [#92](https://github.com/craff/pml/pull/92) |  | update young r t | `fix/foreign-update` (#91) | +211 −14 |
| 61 | [#93](https://github.com/craff/pml/pull/93) |  | Appels terminaux modulo constructeur | `compiler/update-young` (#92) | +367 −37 |
| 62 | [#94](https://github.com/craff/pml/pull/94) |  | Benchmarks en PML, OCaml et C | `compiler/tail-mod-cons` (#93) | +607 −17 |
| 63 | [#95](https://github.com/craff/pml/pull/95) |  | Valeurs calculées à la compilation | `bench/with-c` (#94) | +498 −81 |
| 64 | [#96](https://github.com/craff/pml/pull/96) |  | Récursion sur les entiers machine | `compiler/constants` (#95) | +133 −90 |
| 65 | [#97](https://github.com/craff/pml/pull/97) |  | Annotations sur le code produit | `lib/sized64` (#96) | +380 −85 |
| 66 | [#98](https://github.com/craff/pml/pull/98) |  | Parallel programs in the comparison, with OCaml 5 and C | `compiler/annotations` (#97) | +533 −47 |
| 67 | [#99](https://github.com/craff/pml/pull/99) |  | The minor heap is doubled when the collections cost too much | `bench/compare-parallel` (#98) | +12 −33 |
| 68 | [#100](https://github.com/craff/pml/pull/100) |  | One bounds test for each index in fannkuch | `gc/heap-growth` (#99) | +12 −4 |
| 69 | [#101](https://github.com/craff/pml/pull/101) |  | The operations on arrays are copied at each application | `bench/fannkuch-bounds` (#100) | +98 −17 |
| 70 | [#102](https://github.com/craff/pml/pull/102) |  | Parallel programs of Sandmark, and arrays without bounds tests | `compiler/array-copies` (#101) | +588 −1 |
| 71 | [#103](https://github.com/craff/pml/pull/103) |  | Higher order functions are copied at each application | `bench/sandmark` (#102) | +324 −69 |
| 72 | [#104](https://github.com/craff/pml/pull/104) |  | Matrices in a single array, which change in place | `compiler/hof-copies` (#103) | +345 −22 |
| 73 | [#105](https://github.com/craff/pml/pull/105) |  | A function given as an argument does not read its variables after the call | `lib/matrix` (#104) | +262 −54 |
| 74 | [#106](https://github.com/craff/pml/pull/106) |  | Pairs and constructors are returned in registers when they are only read | `compiler/local-closures` (#105) | +354 −57 |
| 75 | [#107](https://github.com/craff/pml/pull/107) |  | update dans un arbre : quels champs du nœud sont relus | `compiler/unboxed-results` (#106) | +259 −17 |
| 76 | [#108](https://github.com/craff/pml/pull/108) |  | Écritures en place moins chères | `compiler/nested-fields` (#107) | +8 −2 |
| 77 | [#109](https://github.com/craff/pml/pull/109) |  | bench : arbre rouge-noir qui réutilise ses nœuds | `compiler/cheap-writes` (#108) | +113 −0 |
| 78 | [#110](https://github.com/craff/pml/pull/110) |  | update : valeurs cachées dans un tableau ou une application partielle | `bench/rbtree-place` (#109) | +235 −21 |
| 79 | [#112](https://github.com/craff/pml/pull/112) |  | The old record of an update is used, and captured by the closures | `compiler/hidden-aliases` (#110) | +79 −10 |
| 80 | [#113](https://github.com/craff/pml/pull/113) |  | Eight numbers in registers instead of four | `compiler/old-record` (#112) | +7 −7 |
| 81 | [#114](https://github.com/craff/pml/pull/114) | ✅ merge | Floating point numbers: float32 and float64 | `compiler/more-registers` (#113) | +1014 −28 |
| 82 | [#115](https://github.com/craff/pml/pull/115) | ✅ merge | Operations on the bits of the machine integers | `float/types` (#114) | +138 −2 |
| 83 | [#116](https://github.com/craff/pml/pull/116) |  | Floating point numbers from and to strings | `int/bits` (#115) | +1200 −0 |
| 84 | [#117](https://github.com/craff/pml/pull/117) |  | bench: the parallel programs of Sandmark with floating point numbers | `float/strings` (#116) | +409 −24 |
| 85 | [#118](https://github.com/craff/pml/pull/118) |  | Un fil sans tâche attend un peu avant de s'endormir | `bench/sandmark-floats` (#117) | +31 −4 |
| 86 | [#119](https://github.com/craff/pml/pull/119) |  | par_fold : compteur entier machine | `runtime/spin` (#118) | +8 −8 |
| 87 | [#121](https://github.com/craff/pml/pull/121) |  | Résultat faux avec un seul fil : lire l'en-tête de la dernière copie d'un bloc | `bench/par-fold-counter` (#119) | +43 −21 |
| 88 | [#122](https://github.com/craff/pml/pull/122) | ✅ merge | Flottants : axiomes, et l'erreur d'une addition est un flottant | `fix/moved-headers` (#121) | +987 −3 |
| 89 | [#123](https://github.com/craff/pml/pull/123) |  | Fast2Sum et 2Sum, avec leur preuve | `float/axioms` (#122) | +651 −2 |
| 90 | [#124](https://github.com/craff/pml/pull/124) |  | LU parallèle = LU séquentielle, au bit près | `float/two-sum` (#123) | +472 −17 |
| 91 | [#125](https://github.com/craff/pml/pull/125) |  | Sommes de flottants : somme simple et somme compensée, avec leur erreur | `proofs/matrix-change` (#124) | +809 −1 |
| 92 | [#126](https://github.com/craff/pml/pull/126) |  | Produit scalaire et produit matrice × vecteur, avec leur erreur | `float/sums` (#125) | +486 −34 |
| 93 | [#127](https://github.com/craff/pml/pull/127) |  | LU : ce que le programme calcule, et son erreur | `float/dot-product` (#126) | +509 −0 |
| 94 | [#132](https://github.com/craff/pml/pull/132) |  | Benchmarks : le même travail en C, cinq programmes de plus, temps sous les barres | `float/lu-error` (#127) | +308 −54 |
| 95 | [#134](https://github.com/craff/pml/pull/134) |  | Copie, extraction et concaténation de tableaux pour tous les types d'index | `bench/more-c` (#132) | +560 −329 |
| 96 | [#135](https://github.com/craff/pml/pull/135) | 👀 look first | Parts of arrays for all the types of indexes, and a sound join | `lib/blit-indexes` (#134) | +409 −359 |
| 97 | [#136](https://github.com/craff/pml/pull/136) |  | array_ops for all the types of indexes, with proofs | `lib/part-indexes` (#135) | +163 −78 |
| 98 | [#137](https://github.com/craff/pml/pull/137) |  | Example: an error is a continuation that receives a proof | `lib/array-ops-indexes` (#136) | +73 −0 |
| 99 | [#138](https://github.com/craff/pml/pull/138) |  | Errors by continuations: array_concat and array_sub | `examples/product` (#137) | +94 −42 |
| 100 | [#139](https://github.com/craff/pml/pull/139) |  | save does not copy the stack when the continuation is not used after its end | `lib/errors` (#138) | +174 −16 |
| 101 | [#141](https://github.com/craff/pml/pull/141) |  | Benchmarks with tasks that are different | `compiler/save-in-place` (#139) | +364 −8 |
| 102 | [#142](https://github.com/craff/pml/pull/142) |  | The compiled programs on macOS and FreeBSD | `bench/mixed-tasks` (#141) | +77 −24 |
| 103 | [#143](https://github.com/craff/pml/pull/143) |  | Compile for another system | `runtime/unix` (#142) | +94 −14 |
| 104 | [#144](https://github.com/craff/pml/pull/144) |  | The compiled programs on Windows | `compiler/cross` (#143) | +352 −207 |
| 105 | [#149](https://github.com/craff/pml/pull/149) |  | Parallel programs: larger minor heaps, and the time spent waiting | `runtime/windows` (#144) | +41 −20 |
| 106 | [#150](https://github.com/craff/pml/pull/150) |  | Benchmarks in C: two mallocs for all the programs | `gc/heap-limit` (#149) | +11 −8 |
| 107 | [#151](https://github.com/craff/pml/pull/151) |  | Option --axioms: the axioms that each value uses | `bench/two-mallocs` (#150) | +48 −1 |
| 108 | [#153](https://github.com/craff/pml/pull/153) |  | The program does not write in a constant given to a variable | `compiler/axioms` (#151) | +13 −0 |
| 109 | [#152](https://github.com/craff/pml/pull/152) |  | A call which reads the clock is not erased | `fix/constant-update` (#153) | +10 −5 |
| 110 | [#154](https://github.com/craff/pml/pull/154) |  | update: branches of a case analysis, and an error for a call | `fix/clock-calls` (#152) | +24 −2 |
| 111 | [#156](https://github.com/craff/pml/pull/156) |  | CI: shorter tests | `fix/update-ignored` (#154) | +38 −26 |
| 112 | [#155](https://github.com/craff/pml/pull/155) |  | Kernel: an array with all the indexes is not empty | `fix/update-ignored` (#154) | +13 −1 |
| 113 | [#157](https://github.com/craff/pml/pull/157) |  | Patterns inside patterns | `fix/array-of-all-indexes` (#155) | +349 −1 |
| 114 | [#158](https://github.com/craff/pml/pull/158) |  | try … with … | `syntax/deep-patterns` (#157) | +46 −6 |
| 115 | [#160](https://github.com/craff/pml/pull/160) |  | An array constant needs an index for each element | `syntax/try` (#158) | +21 −0 |
| 116 | [#161](https://github.com/craff/pml/pull/161) |  | float32 constants: the small ones in the middle of two numbers | `fix/array-constants` (#160) | +9 −3 |
| 117 | [#163](https://github.com/craff/pml/pull/163) | ✅ merge | Compiler: classes of values with the same uses (no longer quadratic) | `fix/float32-constants` (#161) | +196 −119 |
| 118 | [#165](https://github.com/craff/pml/pull/165) | 👀 look first | Effect of the functions which are not deterministic: ⇒ꜝ and →ꜝ | `compiler/flow-classes` (#163) | +240 −126 |
| 119 | [#167](https://github.com/craff/pml/pull/167) | 👀 look first | try … with … finally … | `syntax/nondeterministic` (#165) | +114 −14 |
| 120 | [#168](https://github.com/craff/pml/pull/168) | ✅ merge | Compare the flow graph with the evaluation in the CI | `syntax/finally` (#167) | +39 −15 |
| 121 | [#169](https://github.com/craff/pml/pull/169) | ✅ merge | Small fields: a field of the same name in another record may be large | `compiler/check-flow` (#168) | +26 −1 |
| 122 | [#170](https://github.com/craff/pml/pull/170) | 👀 look first | Patterns inside patterns in lib and examples | `fix/small-fields` (#169) | +446 −520 |
| 123 | [#171](https://github.com/craff/pml/pull/171) | 👀 look first | Call functions of C: numbers | `lib/patterns` (#170) | +390 −47 |
| 124 | [#172](https://github.com/craff/pml/pull/172) | ✅ merge | Opaque types of C, and definitions that depend on the system | `runtime/c-functions` (#171) | +213 −19 |
| 125 | [#173](https://github.com/craff/pml/pull/173) | ✅ merge | Arrays given to C | `runtime/c-types` (#172) | +290 −68 |
| 126 | [#174](https://github.com/craff/pml/pull/174) | ✅ merge | Compilateur : {} là où le flow n'a que des nombres | `runtime/c-arrays` (#173) | +37 −1 |
| 127 | [#175](https://github.com/craff/pml/pull/175) | 👀 look first | try sans lib/error.pml, et avec tous les effets | `fix/unit-result` (#174) | +27 −4 |
| 128 | [#176](https://github.com/craff/pml/pull/176) | ✅ merge | Expressions de C avec les noms des arguments | `fix/try-types` (#175) | +59 −16 |
| 129 | [#177](https://github.com/craff/pml/pull/177) | 👀 look first | lib/file.pml : lire et écrire des fichiers | `runtime/c-expressions` (#176) | +192 −7 |

## Reviews

- **#39** ✅ merge: `update r t` writes t in the block of r, or the compilation fails; for the typing it is only `let $update = r; t`, so it adds nothing to the logic. About 30 programs (aliases, closures, continuations, lazy values, tasks) gave no wrong value. An update from a call or an `if` was silently ignored: corrected in #154.
- **#41** ✅ merge: The clock of the axiom of choice becomes a global variable changed by an atomic operation; the changes in the runtime and the flow graph were read, and direct uses of χ give the same numbers as the interpreter.
- **#43** ✅ merge: Erases unused variables that call no function, tests with one possible branch, and records with one live field; hidden prints, updates of such records and constructors with a record gave the same results as the interpreter.
- **#44** ✅ merge: Erases the calls without effect whose result is not used. The review found that a call which reads the clock was erased too: corrected in #152.
- **#46** ✅ merge: Adds uint64 to the kernel and the interpreter; every law of lib/uint64.pml was read against wrap-around and division by zero, about 20 small programs with extreme values were run (bad constants, division by zero, loops that wrap are refused), and no false proof was found. Know only that `axiom` accepts any equation, even `true ≡ false`, without a warning; `--axioms` shows it.
- **#47** ✅ merge: Compiles uint64; with the executable of latest, all the operations on 14x14 pairs of extreme values give the same output as the interpreter, with PML_GC=stress, also when the compiler computes no constants in advance. The code of this PR alone was read, not run.
- **#48** ✅ merge: Puts the sizes and the constructor number in the header; more than 1023 values is refused with a message (read, not run), and 300 constructors stored in lists give the same result as the interpreter in latest.
- **#49** ✅ merge: Machine integers raw in fields and closures; 63 raw fields work, 64 are refused with a clear message, never silently. A closure with 63 raw variables is refused too, so this limit can be met before the one of 1023 values.
- **#50** ✅ merge: no defect found.
- **#51** ✅ merge: no defect found. Its change in runtime.c was not read.
- **#52** ✅ merge: the checker and the compiled code agree on everything that was tried.
- **#53** 👀 look first: one defect, corrected by #169: merge both.
- **#54** ✅ merge: the defect of #53 only. The encoding of the packed fields is written twice.
- **#55** ✅ merge: Arrays in the kernel and the interpreter. The review proved false twice, with an array of 2^64 elements and with a constant whose indexes overflow: corrected in #155 and #160. The other laws were read, and no other contradiction was found.
- **#111** ✅ merge: Removes an assert that made PML crash when a lazy value is applied without `force`. The body is reduced the same way with either label, and my small tests (loops through `lazy`, lazy against fun, wrong argument type) are still refused as they should be.
- **#114** ✅ merge: Types float32 and float64: about 1800 random operations at extreme values give the same result in the kernel and in the compiled code. A small float32 constant could be rounded twice: corrected in #161.
- **#115** ✅ merge: Operations on bits for the 8 integer types: the code was read, and shifts at, below and above the size, with negative shifts, agree between the kernel and the compiled code. There is no axiom about these operations.
- **#120** ✅ merge: After a strong application fails on a relation that is not about the argument, the weak one is tried without `auto`; this can only refuse more, never accept more. I tried three programs to get a correct proof refused and found none, but this is not a proof that none exists.
- **#122** ✅ merge: Axioms of the floats: each axiom about the operations, except the two of f64_make/f32_make (only read), was compared with the processor and exact integers on 58 x 58 extreme values per format (zeros, subnormals, bounds, infinities, nan), without any error. The nearest-number axioms were only compared with the neighbours of the result.
- **#128** ✅ merge: Identifies the copies of an imported value by name and position; no false equality accepted. The review found a crash of a local `open` (an older bug), corrected since.
- **#129** ✅ merge: Prints the time of each file, without its includes. Read only, plus the output seen in my runs; when the output is not a terminal, the name of a file that fails is no longer printed alone, only in the error position.
- **#130** ✅ merge: Compiles files in parallel, one process each; exit codes and dependencies are right. The review found that `-j=2` started processes without end, corrected since.
- **#131** ✅ merge: Warns when an automatic proof takes more than 0.1 s. Read only: the result and the exceptions of the proof are unchanged, so it cannot change what is accepted.
- **#133** ✅ merge: Adds one example, a scheduler written with continuations. It is accepted and prints the expected line in the interpreter; I did not run it compiled.
- **#135** 👀 look first: Parts of arrays for all the types of indexes: the axioms were read with empty sides, full ranges and signed bounds, without contradiction. Look at the new use of `eq_expr ~strict:false` in the subtyping rule of arrays (typing.ml).
- **#140** ✅ merge: Rollback uses a list instead of recursion, so a long history no longer overflows the stack. Read only: the changes are undone in the same order, last one first.
- **#146** 👀 look first: touches the typing rule of `check u for t`: `u` must be total. Two lines in `typing.ml`.
- **#147** 👀 look first: `try_eval` with the clock, and the size-change criterion (#148 is inside).
- **#159** 👀 look first: the kernel forgot a condition on a unification variable, which proved false without any axiom. 24 lines are removed; do you remember why they were there (issue #48)?
- **#162** 👀 look first: three more proofs of false, with recursive types at the left of an arrow. Read `eq_body` (compare.ml), the 4 `Variance.monotone` (typing.ml), then `analyse` (variance.ml).
- **#163** ✅ merge: the compiler is no longer quadratic, the code is the same.
- **#164** 👀 look first: the last known proof of false. Three lemmas of examples/cantor_diagonal.pml are removed: they need the hole.
- **#165** 👀 look first: new syntax: the sign `ꜝ` after an arrow. Say if you like it.
- **#166** ✅ merge: one character: `==` instead of `!=`, constraints between effects were forgotten.
- **#167** 👀 look first: `try … with … finally …`: read the limits in the text of the PR.
- **#168** ✅ merge: only a test, except one edge in the flow graph.
- **#169** ✅ merge: wrong layout of two records with the same names, found by the review.
- **#170** 👀 look first: only style in lib, but read `patterns.ml`: a variable could take the place of another one.
- **#171** 👀 look first: functions of C. Read the two lines of `typing.ml`: a value is a strong argument.
- **#172** ✅ merge: opaque types and `#if`: nothing in the kernel, except a new field in the kinds of numbers.
- **#173** ✅ merge: arrays given to C: an array that C changes must be in the result.
- **#174** ✅ merge: a program could crash: {} returned by a function that has the convention of the numbers. Only `give` in lower.ml.
- **#175** 👀 look first: `try` without lib/error.pml. Three lines in `typing.ml`: an argument written as a goal becomes an unknown type.
- **#176** ✅ merge: expressions of C with the names of the arguments.
- **#177** 👀 look first: `lib/file.pml`: the names, and the types of the functions of C, which are axioms.

## Branches to delete

No open PR uses them. Then `git fetch --prune` removes the local copies of their names.

Merged in master:

```sh
git push origin --delete \
  compiler/temporal \
  fix/arrow-inclusion
```

Dead: their PR was closed without a merge.

```sh
git push origin --delete \
  fix/size-change
```

Without a PR, so not in these commands: `bench/pi-blocks`, `check_sub`, `compiler/special`, `compiler/update-proof`, `debug/float-string`, `draft/grammars`, `gc/wait-stats`.

## Local branches

The ones that are not on GitHub:

```sh
git fetch --prune
comm -23 <(git for-each-ref --format='%(refname:lstrip=2)' refs/heads | sort) \
         <(git for-each-ref --format='%(refname:lstrip=3)' refs/remotes/origin | sort)
```

To delete them, add `| xargs git branch -d` from an up-to-date `master`. Git keeps the ones
that are not merged; `git branch -D NAME` deletes one of them anyway.
