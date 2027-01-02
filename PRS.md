# PRs to review

In this order. Each one only shows its own changes, compared to its base.

The reviews are made by an independent agent: ✅ you can merge, 👀 look at the point below before you merge, ❌ I correct it first. Without a mark, it is not reviewed yet.

| | PR | Review | Title | Base | Lines |
|---|---|---|---|---|---|
| 1 | [#164](https://github.com/craff/pml/pull/164) | ✅ merge | delim : ce qui vient de l'extérieur doit avoir un type pur (preuve de faux) | `master` | +406 −36 |
| 2 | [#181](https://github.com/craff/pml/pull/181) |  | CI : seulement le dernier commit de chaque branche | `master` | +5 −0 |
| 3 | [#182](https://github.com/craff/pml/pull/182) | 👀 look first | Flow : terme exécuté mais jamais typé, avec un inconnu utilisé à deux types | `master` | +21 −8 |
| 4 | [#186](https://github.com/craff/pml/pull/186) | ✅ merge | Tailles : la plus petite quand on ne sait rien | `master` | +45 −16 |
| 5 | [#189](https://github.com/craff/pml/pull/189) | 👀 look first | Ctrl-C donne toujours la position | `master` | +33 −7 |
| 6 | [#243](https://github.com/craff/pml/pull/243) | 👀 look first | make install sans opam ni dune | `master` | +36 −16 |
| 7 | [#268](https://github.com/craff/pml/pull/268) | ✅ merge | Une valeur évaluée garde ce qu'elle partage | `master` | +24 −7 |
| 8 | [#39](https://github.com/craff/pml/pull/39) | ✅ merge | update r t : écrire dans l'ancien enregistrement | `master` | +314 −66 |
| 9 | [#41](https://github.com/craff/pml/pull/41) | ✅ merge | Compile l'axiome du choix | `compiler/update` (#39) | +656 −39 |
| 10 | [#43](https://github.com/craff/pml/pull/43) | ✅ merge | Efface les preuves du code compilé | `compiler/clock` (#41) | +189 −41 |
| 11 | [#44](https://github.com/craff/pml/pull/44) | ✅ merge | Efface les appels sans effet dont le résultat ne sert pas | `compiler/erase` (#43) | +154 −11 |
| 12 | [#46](https://github.com/craff/pml/pull/46) | ✅ merge | Entiers machine : uint64 dans le noyau et l'interprète | `compiler/pure-calls` (#44) | +635 −19 |
| 13 | [#47](https://github.com/craff/pml/pull/47) | ✅ merge | Compiler uint64 | `int/uint64` (#46) | +236 −36 |
| 14 | [#48](https://github.com/craff/pml/pull/48) | ✅ merge | Tailles et numéro du constructeur dans l'entête | `compiler/uint64` (#47) | +106 −126 |
| 15 | [#49](https://github.com/craff/pml/pull/49) | ✅ merge | Champs bruts pour les entiers machine | `compiler/header` (#48) | +333 −66 |
| 16 | [#50](https://github.com/craff/pml/pull/50) | ✅ merge | Arguments et résultats bruts pour les entiers machine | `compiler/raw-fields` (#49) | +260 −97 |
| 17 | [#51](https://github.com/craff/pml/pull/51) | ✅ merge | Entiers bruts dans le code polymorphe : deux registres et un masque | `compiler/raw-args` (#50) | +624 −238 |
| 18 | [#52](https://github.com/craff/pml/pull/52) | ✅ merge | Entiers machine de 8 à 64 bits, signés et non signés | `compiler/mixed` (#51) | +596 −76 |
| 19 | [#53](https://github.com/craff/pml/pull/53) | 👀 look first | Petits champs dans l'entête des blocs | `int/sizes` (#52) | +351 −71 |
| 20 | [#54](https://github.com/craff/pml/pull/54) | ✅ merge | repr dans l'entête pour les listes et les arbres polymorphes | `compiler/small-fields` (#53) | +393 −99 |
| 21 | [#55](https://github.com/craff/pml/pull/55) | ✅ merge | Tableaux dans le noyau et l'interprète | `compiler/repr` (#54) | +442 −22 |
| 22 | [#56](https://github.com/craff/pml/pull/56) |  | Compilation des tableaux | `int/arrays` (#55) | +929 −16 |
| 23 | [#57](https://github.com/craff/pml/pull/57) |  | Recherche dichotomique et maximum dans les tableaux, prouvés | `compiler/arrays` (#56) | +518 −0 |
| 24 | [#58](https://github.com/craff/pml/pull/58) |  | Type des index en paramètre des tableaux | `examples/arrays` (#57) | +711 −260 |
| 25 | [#59](https://github.com/craff/pml/pull/59) |  | Continuation appelée par une fonction qui n'alloue pas | `int/array-index` (#58) | +8 −1 |
| 26 | [#60](https://github.com/craff/pml/pull/60) |  | Adresses de champs gardées pendant un appel | `fix/restore-allocation` (#59) | +91 −17 |
| 27 | [#61](https://github.com/craff/pml/pull/61) |  | Mise à jour des tableaux en place | `fix/derived-addresses` (#60) | +165 −30 |
| 28 | [#62](https://github.com/craff/pml/pull/62) |  | Tri stable des tableaux, prouvé | `compiler/array-update` (#61) | +1531 −56 |
| 29 | [#63](https://github.com/craff/pml/pull/63) |  | Échec d'une preuve en temps exponentiel | `examples/array-sort` (#62) | +37 −6 |
| 30 | [#64](https://github.com/craff/pml/pull/64) |  | Charge des threads d'un programme, avec le nom des tâches | `examples/array-sort` (#62) | +169 −13 |
| 31 | [#65](https://github.com/craff/pml/pull/65) |  | Benchmarks : fold et tri fusion parallèles | `bench/trace` (#64) | +206 −0 |
| 32 | [#66](https://github.com/craff/pml/pull/66) |  | Les tas mineurs de tous les threads tiennent dans le cache partagé | `bench/parallel-sort` (#65) | +18 −1 |
| 33 | [#67](https://github.com/craff/pml/pull/67) |  | Les gros tableaux sont alloués dans le tas majeur | `gc/shared-cache` (#66) | +88 −8 |
| 34 | [#68](https://github.com/craff/pml/pull/68) |  | Retirer les copies de variables inutiles | `gc/big-arrays` (#67) | +1 −0 |
| 35 | [#70](https://github.com/craff/pml/pull/70) |  | Littéraux pour les caractères et les chaînes | `compiler/unused-copies` (#68) | +247 −15 |
| 36 | [#71](https://github.com/craff/pml/pull/71) |  | Tableaux remplis après leur création : concat et sub en PML | `lib/strings` (#70) | +441 −23 |
| 37 | [#72](https://github.com/craff/pml/pull/72) |  | Écrire dans un tableau sans test à chaque tour | `lib/array-new` (#71) | +325 −22 |
| 38 | [#73](https://github.com/craff/pml/pull/73) |  | Vectoriser les boucles sur les tableaux | `compiler/resolve` (#72) | +5 −1 |
| 39 | [#74](https://github.com/craff/pml/pull/74) |  | Copier dans un tableau existant : array_blit | `compiler/vectorize` (#73) | +56 −32 |
| 40 | [#75](https://github.com/craff/pml/pull/75) |  | Une case écrite plusieurs fois n'est qu'une fois dans la liste du GC mineur | `lib/array-blit` (#74) | +93 −6 |
| 41 | [#76](https://github.com/craff/pml/pull/76) |  | Pas de recherche de cycle à l'ajout d'un tableau littéral | `gc/written-fields` (#75) | +16 −9 |
| 42 | [#77](https://github.com/craff/pml/pull/77) |  | Fusion de deux tableaux dans un tableau non initialisé | `kernel/array-cycle` (#76) | +149 −19 |
| 43 | [#79](https://github.com/craff/pml/pull/79) |  | Morceaux de tableaux, modifiables séparément | `bench/merge-new` (#77) | +600 −116 |
| 44 | [#80](https://github.com/craff/pml/pull/80) |  | Mises à jour en place dans une tâche | `lib/array-split` (#79) | +133 −12 |
| 45 | [#81](https://github.com/craff/pml/pull/81) |  | Fusion parallèle de tableaux | `compiler/task-update` (#80) | +230 −8 |
| 46 | [#82](https://github.com/craff/pml/pull/82) |  | Ne pas passer les arguments inutilisés | `bench/parallel-merge` (#81) | +49 −5 |
| 47 | [#85](https://github.com/craff/pml/pull/85) |  | Note sur la variance | `compiler/unused-args` (#82) | +15 −0 |
| 48 | [#87](https://github.com/craff/pml/pull/87) |  | Découpage de compile.ml et de runtime.c | `doc/variance` (#85) | +4883 −4864 |
| 49 | [#88](https://github.com/craff/pml/pull/88) |  | GC mineur : promouvoir tout de suite quand beaucoup de blocs survivent | `compiler/split` (#87) | +61 −12 |
| 50 | [#89](https://github.com/craff/pml/pull/89) |  | Benchmarks : tri fusion de listes en place | `gc/promote-early` (#88) | +170 −0 |
| 51 | [#90](https://github.com/craff/pml/pull/90) |  | Benchmarks : tri de listes comparé à OCaml | `bench/sort-in-place` (#89) | +164 −0 |
| 52 | [#91](https://github.com/craff/pml/pull/91) |  | Mise à jour d'un bloc du tas mineur d'un autre thread | `bench/list-sort` (#90) | +10 −2 |
| 53 | [#92](https://github.com/craff/pml/pull/92) |  | update young r t | `fix/foreign-update` (#91) | +211 −14 |
| 54 | [#93](https://github.com/craff/pml/pull/93) |  | Appels terminaux modulo constructeur | `compiler/update-young` (#92) | +367 −37 |
| 55 | [#94](https://github.com/craff/pml/pull/94) |  | Benchmarks en PML, OCaml et C | `compiler/tail-mod-cons` (#93) | +607 −17 |
| 56 | [#95](https://github.com/craff/pml/pull/95) |  | Valeurs calculées à la compilation | `bench/with-c` (#94) | +498 −81 |
| 57 | [#96](https://github.com/craff/pml/pull/96) |  | Récursion sur les entiers machine | `compiler/constants` (#95) | +133 −90 |
| 58 | [#97](https://github.com/craff/pml/pull/97) |  | Annotations sur le code produit | `lib/sized64` (#96) | +380 −85 |
| 59 | [#98](https://github.com/craff/pml/pull/98) |  | Parallel programs in the comparison, with OCaml 5 and C | `compiler/annotations` (#97) | +533 −47 |
| 60 | [#99](https://github.com/craff/pml/pull/99) |  | The minor heap is doubled when the collections cost too much | `bench/compare-parallel` (#98) | +12 −33 |
| 61 | [#100](https://github.com/craff/pml/pull/100) |  | One bounds test for each index in fannkuch | `gc/heap-growth` (#99) | +12 −4 |
| 62 | [#101](https://github.com/craff/pml/pull/101) |  | The operations on arrays are copied at each application | `bench/fannkuch-bounds` (#100) | +98 −17 |
| 63 | [#102](https://github.com/craff/pml/pull/102) |  | Parallel programs of Sandmark, and arrays without bounds tests | `compiler/array-copies` (#101) | +588 −1 |
| 64 | [#103](https://github.com/craff/pml/pull/103) |  | Higher order functions are copied at each application | `bench/sandmark` (#102) | +324 −69 |
| 65 | [#104](https://github.com/craff/pml/pull/104) |  | Matrices in a single array, which change in place | `compiler/hof-copies` (#103) | +345 −22 |
| 66 | [#105](https://github.com/craff/pml/pull/105) |  | A function given as an argument does not read its variables after the call | `lib/matrix` (#104) | +262 −54 |
| 67 | [#106](https://github.com/craff/pml/pull/106) |  | Pairs and constructors are returned in registers when they are only read | `compiler/local-closures` (#105) | +354 −57 |
| 68 | [#107](https://github.com/craff/pml/pull/107) |  | update dans un arbre : quels champs du nœud sont relus | `compiler/unboxed-results` (#106) | +259 −17 |
| 69 | [#108](https://github.com/craff/pml/pull/108) |  | Écritures en place moins chères | `compiler/nested-fields` (#107) | +8 −2 |
| 70 | [#109](https://github.com/craff/pml/pull/109) |  | bench : arbre rouge-noir qui réutilise ses nœuds | `compiler/cheap-writes` (#108) | +113 −0 |
| 71 | [#110](https://github.com/craff/pml/pull/110) |  | update : valeurs cachées dans un tableau ou une application partielle | `bench/rbtree-place` (#109) | +235 −21 |
| 72 | [#112](https://github.com/craff/pml/pull/112) |  | The old record of an update is used, and captured by the closures | `compiler/hidden-aliases` (#110) | +79 −10 |
| 73 | [#113](https://github.com/craff/pml/pull/113) |  | Eight numbers in registers instead of four | `compiler/old-record` (#112) | +7 −7 |
| 74 | [#114](https://github.com/craff/pml/pull/114) | ✅ merge | Floating point numbers: float32 and float64 | `compiler/more-registers` (#113) | +1014 −28 |
| 75 | [#115](https://github.com/craff/pml/pull/115) | ✅ merge | Operations on the bits of the machine integers | `float/types` (#114) | +138 −2 |
| 76 | [#116](https://github.com/craff/pml/pull/116) |  | Floating point numbers from and to strings | `int/bits` (#115) | +1200 −0 |
| 77 | [#117](https://github.com/craff/pml/pull/117) |  | bench: the parallel programs of Sandmark with floating point numbers | `float/strings` (#116) | +409 −24 |
| 78 | [#118](https://github.com/craff/pml/pull/118) |  | Un fil sans tâche attend un peu avant de s'endormir | `bench/sandmark-floats` (#117) | +31 −4 |
| 79 | [#119](https://github.com/craff/pml/pull/119) |  | par_fold : compteur entier machine | `runtime/spin` (#118) | +8 −8 |
| 80 | [#121](https://github.com/craff/pml/pull/121) |  | Résultat faux avec un seul fil : lire l'en-tête de la dernière copie d'un bloc | `bench/par-fold-counter` (#119) | +43 −21 |
| 81 | [#122](https://github.com/craff/pml/pull/122) | ✅ merge | Flottants : axiomes, et l'erreur d'une addition est un flottant | `fix/moved-headers` (#121) | +987 −3 |
| 82 | [#123](https://github.com/craff/pml/pull/123) |  | Fast2Sum et 2Sum, avec leur preuve | `float/axioms` (#122) | +651 −2 |
| 83 | [#124](https://github.com/craff/pml/pull/124) |  | LU parallèle = LU séquentielle, au bit près | `float/two-sum` (#123) | +472 −17 |
| 84 | [#125](https://github.com/craff/pml/pull/125) |  | Sommes de flottants : somme simple et somme compensée, avec leur erreur | `proofs/matrix-change` (#124) | +809 −1 |
| 85 | [#126](https://github.com/craff/pml/pull/126) |  | Produit scalaire et produit matrice × vecteur, avec leur erreur | `float/sums` (#125) | +486 −34 |
| 86 | [#127](https://github.com/craff/pml/pull/127) |  | LU : ce que le programme calcule, et son erreur | `float/dot-product` (#126) | +509 −0 |
| 87 | [#132](https://github.com/craff/pml/pull/132) |  | Benchmarks : le même travail en C, cinq programmes de plus, temps sous les barres | `float/lu-error` (#127) | +308 −54 |
| 88 | [#134](https://github.com/craff/pml/pull/134) |  | Copie, extraction et concaténation de tableaux pour tous les types d'index | `bench/more-c` (#132) | +560 −329 |
| 89 | [#135](https://github.com/craff/pml/pull/135) | 👀 look first | Parts of arrays for all the types of indexes, and a sound join | `lib/blit-indexes` (#134) | +409 −359 |
| 90 | [#136](https://github.com/craff/pml/pull/136) |  | array_ops for all the types of indexes, with proofs | `lib/part-indexes` (#135) | +163 −78 |
| 91 | [#137](https://github.com/craff/pml/pull/137) |  | Example: an error is a continuation that receives a proof | `lib/array-ops-indexes` (#136) | +73 −0 |
| 92 | [#138](https://github.com/craff/pml/pull/138) |  | Errors by continuations: array_concat and array_sub | `examples/product` (#137) | +94 −42 |
| 93 | [#139](https://github.com/craff/pml/pull/139) |  | save does not copy the stack when the continuation is not used after its end | `lib/errors` (#138) | +174 −16 |
| 94 | [#141](https://github.com/craff/pml/pull/141) |  | Benchmarks with tasks that are different | `compiler/save-in-place` (#139) | +364 −8 |
| 95 | [#142](https://github.com/craff/pml/pull/142) |  | The compiled programs on macOS and FreeBSD | `bench/mixed-tasks` (#141) | +77 −24 |
| 96 | [#143](https://github.com/craff/pml/pull/143) |  | Compile for another system | `runtime/unix` (#142) | +94 −14 |
| 97 | [#144](https://github.com/craff/pml/pull/144) |  | The compiled programs on Windows | `compiler/cross` (#143) | +352 −207 |
| 98 | [#149](https://github.com/craff/pml/pull/149) |  | Parallel programs: larger minor heaps, and the time spent waiting | `runtime/windows` (#144) | +41 −20 |
| 99 | [#150](https://github.com/craff/pml/pull/150) |  | Benchmarks in C: two mallocs for all the programs | `gc/heap-limit` (#149) | +11 −8 |
| 100 | [#151](https://github.com/craff/pml/pull/151) |  | Option --axioms: the axioms that each value uses | `bench/two-mallocs` (#150) | +48 −1 |
| 101 | [#153](https://github.com/craff/pml/pull/153) |  | The program does not write in a constant given to a variable | `compiler/axioms` (#151) | +13 −0 |
| 102 | [#152](https://github.com/craff/pml/pull/152) |  | A call which reads the clock is not erased | `fix/constant-update` (#153) | +10 −5 |
| 103 | [#154](https://github.com/craff/pml/pull/154) |  | update: branches of a case analysis, and an error for a call | `fix/clock-calls` (#152) | +24 −2 |
| 104 | [#156](https://github.com/craff/pml/pull/156) |  | CI: shorter tests | `fix/update-ignored` (#154) | +38 −26 |
| 105 | [#155](https://github.com/craff/pml/pull/155) |  | Kernel: an array with all the indexes is not empty | `fix/update-ignored` (#154) | +13 −1 |
| 106 | [#157](https://github.com/craff/pml/pull/157) |  | Patterns inside patterns | `fix/array-of-all-indexes` (#155) | +349 −1 |
| 107 | [#158](https://github.com/craff/pml/pull/158) |  | try … with … | `syntax/deep-patterns` (#157) | +46 −6 |
| 108 | [#160](https://github.com/craff/pml/pull/160) |  | An array constant needs an index for each element | `syntax/try` (#158) | +21 −0 |
| 109 | [#161](https://github.com/craff/pml/pull/161) |  | float32 constants: the small ones in the middle of two numbers | `fix/array-constants` (#160) | +9 −3 |
| 110 | [#163](https://github.com/craff/pml/pull/163) | ✅ merge | Compiler: classes of values with the same uses (no longer quadratic) | `fix/float32-constants` (#161) | +196 −119 |
| 111 | [#165](https://github.com/craff/pml/pull/165) | 👀 look first | Effect of the functions which are not deterministic: ⇒ꜝ and →ꜝ | `compiler/flow-classes` (#163) | +240 −126 |
| 112 | [#167](https://github.com/craff/pml/pull/167) | 👀 look first | try … with … finally … | `syntax/nondeterministic` (#165) | +114 −14 |
| 113 | [#168](https://github.com/craff/pml/pull/168) | ✅ merge | Compare the flow graph with the evaluation in the CI | `syntax/finally` (#167) | +39 −15 |
| 114 | [#169](https://github.com/craff/pml/pull/169) | ✅ merge | Small fields: a field of the same name in another record may be large | `compiler/check-flow` (#168) | +26 −1 |
| 115 | [#170](https://github.com/craff/pml/pull/170) | 👀 look first | Patterns inside patterns in lib and examples | `fix/small-fields` (#169) | +446 −520 |
| 116 | [#171](https://github.com/craff/pml/pull/171) | 👀 look first | Call functions of C: numbers | `lib/patterns` (#170) | +390 −47 |
| 117 | [#172](https://github.com/craff/pml/pull/172) | ✅ merge | Opaque types of C, and definitions that depend on the system | `runtime/c-functions` (#171) | +213 −19 |
| 118 | [#173](https://github.com/craff/pml/pull/173) | ✅ merge | Arrays given to C | `runtime/c-types` (#172) | +290 −68 |
| 119 | [#174](https://github.com/craff/pml/pull/174) | ✅ merge | Compilateur : {} là où le flow n'a que des nombres | `runtime/c-arrays` (#173) | +37 −1 |
| 120 | [#175](https://github.com/craff/pml/pull/175) | 👀 look first | try sans lib/error.pml, et avec tous les effets | `fix/unit-result` (#174) | +27 −4 |
| 121 | [#176](https://github.com/craff/pml/pull/176) | ✅ merge | Expressions de C avec les noms des arguments | `fix/try-types` (#175) | +59 −16 |
| 122 | [#177](https://github.com/craff/pml/pull/177) | 👀 look first | lib/file.pml : lire et écrire des fichiers | `runtime/c-expressions` (#176) | +202 −10 |
| 123 | [#178](https://github.com/craff/pml/pull/178) | ✅ merge | Compilateur : les bornes d'un tableau ne dépendent pas de ses éléments | `lib/files` (#177) | +39 −14 |
| 124 | [#179](https://github.com/craff/pml/pull/179) | 👀 look first | GC : un thread n'attend plus les copies des autres sans raison | `compiler/array-bounds` (#178) | +30 −11 |
| 125 | [#183](https://github.com/craff/pml/pull/183) | 👀 look first | GC : une liste en construction n'est plus copiée cellule par cellule | `gc/wait-less` (#179) | +29 −4 |
| 126 | [#184](https://github.com/craff/pml/pull/184) | 👀 look first | GC : le GC mineur n'attend plus jamais les autres threads | `gc/written-fields-parallel` (#183) | +97 −67 |
| 127 | [#180](https://github.com/craff/pml/pull/180) | 👀 look first | Sockets : epoll, kqueue et ports de complétion | `compiler/array-bounds` (#178) | +476 −2 |
| 128 | [#185](https://github.com/craff/pml/pull/185) | 👀 look first | lib/tasks.pml : beaucoup de connexions sur un thread, avec des continuations | `lib/sockets` (#180) | +219 −0 |
| 129 | [#187](https://github.com/craff/pml/pull/187) | ✅ merge | Benchmarks : par_sort par étages, en PML, OCaml et C | `lib/tasks` (#185) | +436 −3 |
| 130 | [#188](https://github.com/craff/pml/pull/188) | 👀 look first | Attendre dans une fonction C sans arrêter le GC | `bench/par-sort-stages` (#187) | +107 −16 |
| 131 | [#190](https://github.com/craff/pml/pull/190) | ✅ merge | Benchmarks : quatre programmes de plus en C | `runtime/wait-in-c` (#188) | +216 −27 |
| 132 | [#191](https://github.com/craff/pml/pull/191) | 👀 look first | Tâches : plusieurs attentes par socket, fermeture, erreurs | `bench/c-versions` (#190) | +143 −57 |
| 133 | [#192](https://github.com/craff/pml/pull/192) | 👀 look first | Le scheduler ne perd aucune tâche (preuve) | `lib/tasks-close` (#191) | +350 −89 |
| 134 | [#193](https://github.com/craff/pml/pull/193) | 👀 look first | Scheduler : après une attente, une tâche est prête (preuve) | `lib/tasks-proof` (#192) | +55 −2 |
| 135 | [#194](https://github.com/craff/pml/pull/194) | ✅ merge | Syntaxe : { t with champ = u } | `lib/wait-contract` (#193) | +133 −32 |
| 136 | [#195](https://github.com/craff/pml/pull/195) | 👀 look first | Bug du GC : adresse de champ gardée pendant un appel | `syntax/record-with` (#194) | +155 −1 |
| 137 | [#196](https://github.com/craff/pml/pull/196) | ✅ merge | Syntaxe : ¬ p, et plusieurs conditions sans parenthèses | `fix/field-choices` (#195) | +135 −112 |
| 138 | [#197](https://github.com/craff/pml/pull/197) | ✅ merge | Syntaxe : entiers machine dans les motifs | `syntax/conditions` (#196) | +82 −34 |
| 139 | [#198](https://github.com/craff/pml/pull/198) | ✅ merge | Syntaxe : moins de mots réservés | `syntax/number-patterns` (#197) | +54 −17 |
| 140 | [#199](https://github.com/craff/pml/pull/199) | ✅ merge | Livre : les motifs imbriqués | `syntax/fewer-keywords` (#198) | +38 −0 |
| 141 | [#200](https://github.com/craff/pml/pull/200) | ✅ merge | Test du GC : lib compilée une seule fois | `doc/patterns` (#199) | +4 −0 |
| 142 | [#201](https://github.com/craff/pml/pull/201) | 👀 look first | Sockets : version 6 de IP et noms de machines | `fix/stress-start` (#200) | +169 −47 |
| 143 | [#202](https://github.com/craff/pml/pull/202) | ✅ merge | « if a || b » accepté sans annotation | `lib/ipv6` (#201) | +8 −1 |
| 144 | [#203](https://github.com/craff/pml/pull/203) | 👀 look first | PMLHttp : la première page | `lib/or-in-if` (#202) | +445 −49 |
| 145 | [#204](https://github.com/craff/pml/pull/204) | 👀 look first | Tableaux modifiés par C : refus à tort après catch_io | `lib/http` (#203) | +3 −2 |
| 146 | [#205](https://github.com/craff/pml/pull/205) | ✅ merge | PMLHttp : fichiers statiques, sans sortir du répertoire (prouvé) | `fix/array-shapes` (#204) | +200 −29 |
| 147 | [#206](https://github.com/craff/pml/pull/206) | 👀 look first | Tâches : une limite au temps d'attente | `lib/http-files` (#205) | +200 −84 |
| 148 | [#207](https://github.com/craff/pml/pull/207) | 👀 look first | PMLHttp : dates, 304 et répertoires | `lib/task-deadlines` (#206) | +117 −30 |
| 149 | [#208](https://github.com/craff/pml/pull/208) | ✅ merge | PMLHttp : une limite pour l'en-tête entier | `lib/http-dates` (#207) | +10 −6 |
| 150 | [#209](https://github.com/craff/pml/pull/209) | ✅ merge | Compilateur : un entier lu dans un champ mélangé reste un entier | `lib/http-header-time` (#208) | +72 −6 |
| 151 | [#210](https://github.com/craff/pml/pull/210) | ✅ merge | Dates écrites dans un seul tableau | `compiler/number-fields` (#209) | +12 −8 |
| 152 | [#211](https://github.com/craff/pml/pull/211) | 👀 look first | PMLHttp : une partie d'un fichier | `lib/fast-date` (#210) | +86 −13 |
| 153 | [#212](https://github.com/craff/pml/pull/212) | 👀 look first | PMLHttp : corps des requêtes | `lib/http-range` (#211) | +103 −42 |
| 154 | [#213](https://github.com/craff/pml/pull/213) | 👀 look first | PMLHttp : plusieurs fils | `lib/http-body` (#212) | +29 −10 |
| 155 | [#214](https://github.com/craff/pml/pull/214) | ✅ merge | Mise à jour sur place dans le corps d'un save | `lib/http-threads` (#213) | +25 −4 |
| 156 | [#215](https://github.com/craff/pml/pull/215) | ✅ merge | PMLHttp : lire dans un seul tampon, sans allouer | `compiler/save-body` (#214) | +217 −150 |
| 157 | [#216](https://github.com/craff/pml/pull/216) | 👀 look first | PMLHttp : sendfile sous Linux | `lib/http-buffer` (#215) | +43 −13 |
| 158 | [#217](https://github.com/craff/pml/pull/217) | ✅ merge | PMLHttp : arrêt quand il n'y a plus de client, et test à plusieurs fils | `lib/http-sendfile` (#216) | +70 −7 |
| 159 | [#218](https://github.com/craff/pml/pull/218) | ✅ merge | PMLHttp : une limite de temps pour le corps d'une requête | `lib/http-stop` (#217) | +6 −3 |
| 160 | [#219](https://github.com/craff/pml/pull/219) | ✅ merge | PMLHttp : les corps en morceaux (Transfer-Encoding: chunked) | `lib/http-slow-body` (#218) | +156 −25 |
| 161 | [#220](https://github.com/craff/pml/pull/220) | 👀 look first | PMLHttp : arrêter le serveur sur demande | `lib/http-chunked` (#219) | +207 −88 |
| 162 | [#221](https://github.com/craff/pml/pull/221) | ✅ merge | Déplacer une région dans un tableau, en place | `lib/http-stop-now` (#220) | +240 −0 |
| 163 | [#222](https://github.com/craff/pml/pull/222) | ✅ merge | PMLHttp : refuser les noms et les adresses hors de la grammaire | `lib/array-move` (#221) | +35 −9 |
| 164 | [#223](https://github.com/craff/pml/pull/223) | ✅ merge | Fusion de deux tableaux, prouvée égale à celle des listes | `lib/http-names` (#222) | +412 −0 |
| 165 | [#224](https://github.com/craff/pml/pull/224) | ✅ merge | PMLHttp : les tubes ne bloquent plus le serveur, et 503 quand un fichier ne s'ouvre pas | `lib/sorted-merge` (#223) | +41 −4 |
| 166 | [#225](https://github.com/craff/pml/pull/225) | 👀 look first | Fusion parallèle de deux tableaux triés, prouvée | `lib/http-special-files` (#224) | +799 −155 |
| 167 | [#226](https://github.com/craff/pml/pull/226) | 👀 look first | PMLHttp : l'en-tête et le fichier dans le même paquet | `lib/par-merge` (#225) | +60 −25 |
| 168 | [#227](https://github.com/craff/pml/pull/227) | 👀 look first | Ctrl-C : un programme peut finir proprement, et arrêter le serveur | `lib/http-fill-buffer` (#226) | +152 −7 |
| 169 | [#228](https://github.com/craff/pml/pull/228) | ✅ merge | Une attente ne compte plus pour un client (tests bloqués sur macOS) | `runtime/interrupt` (#227) | +31 −17 |
| 170 | [#229](https://github.com/craff/pml/pull/229) | 👀 look first | Compilateur : les deux parties d'un tableau et les autres fils | `fix/accept-count` (#228) | +38 −0 |
| 171 | [#230](https://github.com/craff/pml/pull/230) | ✅ merge | Tri parallèle de tableaux, prouvé | `compiler/parts-threads` (#229) | +268 −432 |
| 172 | [#231](https://github.com/craff/pml/pull/231) | ✅ merge | Création parallèle de tableaux, prouvée, pour tous les types d'indices | `lib/par-sort` (#230) | +223 −78 |
| 173 | [#232](https://github.com/craff/pml/pull/232) | 👀 look first | Mises à jour en place : résultat faux avec un tableau coupé dans une fonction récursive | `lib/par-init` (#231) | +73 −2 |
| 174 | [#233](https://github.com/craff/pml/pull/233) | ✅ merge | Matrices pour tous les types d'indices | `fix/cut-names` (#232) | +108 −0 |
| 175 | [#234](https://github.com/craff/pml/pull/234) | ✅ merge | Recherche et boucles sur les indices, sans copie en nat | `lib/table` (#233) | +40 −32 |
| 176 | [#235](https://github.com/craff/pml/pull/235) | ✅ merge | PMLHttp : GET http://machine/chemin | `lib/nat-loops` (#234) | +19 −4 |
| 177 | [#236](https://github.com/craff/pml/pull/236) | 👀 look first | PMLHttp refuse les nouveaux clients pendant l'arrêt | `lib/http-absolute` (#235) | +31 −19 |
| 178 | [#237](https://github.com/craff/pml/pull/237) | ✅ merge | Preuve de la fusion de deux parties plus rapide | `lib/http-end-listening` (#236) | +3 −2 |
| 179 | [#238](https://github.com/craff/pml/pull/238) | 👀 look first | Dossiers, ajout à la fin d'un fichier, entrée et sortie standard | `lib/slow-proofs` (#237) | +151 −0 |
| 180 | [#239](https://github.com/craff/pml/pull/239) | ✅ merge | Message d'erreur d'un effet refusé : pml s'arrêtait | `lib/directories` (#238) | +6 −3 |
| 181 | [#240](https://github.com/craff/pml/pull/240) | ✅ merge | PMLHttp : pause quand il y a trop de fichiers ouverts | `fix/print-positions` (#239) | +15 −2 |
| 182 | [#242](https://github.com/craff/pml/pull/242) | 👀 look first | close et open agissent sur toutes les copies d'une définition | `lib/http-pause` (#240) | +23 −2 |
| 183 | [#241](https://github.com/craff/pml/pull/241) | 👀 look first | Entiers de taille quelconque : addition, soustraction et comparaison prouvées | `fix/open-close-copies` (#242) | +265 −5 |
| 184 | [#244](https://github.com/craff/pml/pull/244) | 👀 look first | Shaders écrits en PML, exécutés par le processeur ou par la carte | `lib/bignat-laws` (#241) | +235 −0 |
| 185 | [#245](https://github.com/craff/pml/pull/245) | ✅ merge | Le serveur web part dans PMLHttp | `lib/shader` (#244) | +13 −1113 |
| 186 | [#246](https://github.com/craff/pml/pull/246) | ✅ merge | Une fenêtre X11, sans bibliothèque C | `lib/without-http` (#245) | +231 −0 |
| 187 | [#247](https://github.com/craff/pml/pull/247) | 👀 look first | Scènes : des objets avec leur shader, et l'objet sous la souris | `lib/x11` (#246) | +204 −40 |
| 188 | [#248](https://github.com/craff/pml/pull/248) | ✅ merge | lib: fenêtres Wayland, interface commune avec X11, programmes à fenêtre | `lib/scene` (#247) | +380 −86 |
| 189 | [#249](https://github.com/craff/pml/pull/249) | 👀 look first | lib: fenêtres Windows et macOS, événements de la souris | `lib/wayland` (#248) | +509 −24 |
| 190 | [#250](https://github.com/craff/pml/pull/250) | ✅ merge | Lecture linéaire des longues chaînes | `lib/native-windows` (#249) | +13 −24 |
| 191 | [#251](https://github.com/craff/pml/pull/251) | 👀 look first | Compilateur : les longs tableaux écrits dans le programme sont des données | `parser/long-strings` (#250) | +52 −1 |
| 192 | [#252](https://github.com/craff/pml/pull/252) | ✅ merge | lib: polices TrueType, UTF-8 et dessins en pixels | `compiler/constant-arrays` (#251) | +559 −3 |
| 193 | [#253](https://github.com/craff/pml/pull/253) | 👀 look first | lib: objets d'interface, placement, programmes avec une interface | `lib/fonts` (#252) | +317 −48 |
| 194 | [#254](https://github.com/craff/pml/pull/254) | ✅ merge | lib: Unicode, produit par un programme en PML | `lib/controls` (#253) | +167 −0 |
| 195 | [#255](https://github.com/craff/pml/pull/255) | 👀 look first | lib: clavier sur les quatre systèmes, champ de texte | `lib/unicode` (#254) | +617 −78 |
| 196 | [#256](https://github.com/craff/pml/pull/256) | ✅ merge | tests: applications partielles et mises à jour en place | `lib/keyboard` (#255) | +43 −0 |
| 197 | [#257](https://github.com/craff/pml/pull/257) | ✅ merge | lib: objets que l'on tire avec la souris | `tests/partial` (#256) | +23 −2 |
| 198 | [#258](https://github.com/craff/pml/pull/258) | 👀 look first | lib: boucles à plusieurs variables dans les shaders | `lib/drag` (#257) | +60 −14 |
| 199 | [#259](https://github.com/craff/pml/pull/259) | ✅ merge | lib: scènes dessinées en parallèle, grossières pendant un mouvement | `lib/shader-loops` (#258) | +41 −26 |
| 200 | [#260](https://github.com/craff/pml/pull/260) | ✅ merge | lib: sin, cos, exp, log… en PML | `lib/parallel-pictures` (#259) | +131 −0 |
| 201 | [#261](https://github.com/craff/pml/pull/261) | 👀 look first | Les entiers dans les blocs et les champs gardent leur type | `lib/functions` (#260) | +172 −59 |
| 202 | [#262](https://github.com/craff/pml/pull/262) | ✅ merge | La dernière passe de LLVM n'arrête plus la compilation | `fix/number-types` (#261) | +4 −1 |
| 203 | [#263](https://github.com/craff/pml/pull/263) | 👀 look first | Les scènes dessinées par la carte graphique, en GLSL | `fix/llvm-combine` (#262) | +417 −174 |
| 204 | [#264](https://github.com/craff/pml/pull/264) | 👀 look first | Des solides dans l'espace : lumière, ombres et miroirs | `lib/card` (#263) | +410 −6 |
| 205 | [#265](https://github.com/craff/pml/pull/265) | 👀 look first | Dialogues, raccourcis, et une question avant de quitter | `lib/space` (#264) | +109 −30 |
| 206 | [#266](https://github.com/craff/pml/pull/266) | 👀 look first | Les sphères de Dandelin : animation et preuve | `lib/dialog` (#265) | +276 −19 |
| 207 | [#267](https://github.com/craff/pml/pull/267) | ✅ merge | Un curseur, le défilement avec la molette, et une liste | `lib/dandelin` (#266) | +168 −7 |
| 208 | [#269](https://github.com/craff/pml/pull/269) | ✅ merge | Un fichier est lu sans option, pour changer son tableau en place | `lib/scroll` (#267) | +7 −5 |
| 209 | [#270](https://github.com/craff/pml/pull/270) | 👀 look first | L'analyse des mises à jour regarde seulement ce qui a changé | `lib/file-copies` (#269) | +14 −10 |
| 210 | [#271](https://github.com/craff/pml/pull/271) | 👀 look first | Effets d'un programme à fenêtre, et un dialogue de fichier | `compiler/temporal-speed` (#270) | +238 −14 |
| 211 | [#272](https://github.com/craff/pml/pull/272) | 👀 look first | compiler: the analyses are faster | `lib/effects` (#271) | +218 −129 |
| 212 | [#273](https://github.com/craff/pml/pull/273) | ✅ merge | compiler: two structures that LLVM refused | `compiler/analysis-speed` (#272) | +11 −3 |
| 213 | [#274](https://github.com/craff/pml/pull/274) | 👀 look first | lib: smooth scenes | `fix/freeze` (#273) | +64 −32 |
| 214 | [#275](https://github.com/craff/pml/pull/275) | 👀 look first | lib: tabs and menus | `lib/smooth` (#274) | +184 −0 |
| 215 | [#276](https://github.com/craff/pml/pull/276) | ✅ merge | lib: a question when a window is closed | `lib/menu` (#275) | +54 −30 |
| 216 | [#277](https://github.com/craff/pml/pull/277) | 👀 look first | lib: a border that moves, and an editor with colors | `lib/closing` (#276) | +299 −0 |
| 217 | [#278](https://github.com/craff/pml/pull/278) | 👀 look first | lib: clipboard, undo and Tab | `lib/editor` (#277) | +486 −85 |
| 218 | [#279](https://github.com/craff/pml/pull/279) | 👀 look first | lib: transparent objects | `lib/clipboard` (#278) | +162 −54 |
| 219 | [#280](https://github.com/craff/pml/pull/280) | 👀 look first | compiler: faster live analysis and links of arrays | `lib/transparent` (#279) | +8 −7 |
| 220 | [#281](https://github.com/craff/pml/pull/281) | ✅ merge | A proof knows the calls in the arguments of its lemmas | `compiler/array-links` (#280) | +78 −45 |
| 221 | [#282](https://github.com/craff/pml/pull/282) | ✅ merge | Trees and tables in the interfaces | `kernel/name-arguments` (#281) | +346 −63 |
| 222 | [#283](https://github.com/craff/pml/pull/283) | ✅ merge | The keyboard chooses a row in lists, trees and tables | `lib/tables` (#282) | +96 −41 |
| 223 | [#284](https://github.com/craff/pml/pull/284) | 👀 look first | Merge master and #268 in the stack | `lib/row-keys` (#283) | +1301 −344 |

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
- **#114** ✅ merge: Types float32 and float64: about 1800 random operations at extreme values give the same result in the kernel and in the compiled code. A small float32 constant could be rounded twice: corrected in #161.
- **#115** ✅ merge: Operations on bits for the 8 integer types: the code was read, and shifts at, below and above the size, with negative shifts, agree between the kernel and the compiled code. There is no axiom about these operations.
- **#122** ✅ merge: Axioms of the floats: each axiom about the operations, except the two of f64_make/f32_make (only read), was compared with the processor and exact integers on 58 x 58 extreme values per format (zeros, subnormals, bounds, infinities, nan), without any error. The nearest-number axioms were only compared with the neighbours of the result.
- **#135** 👀 look first: Parts of arrays for all the types of indexes: the axioms were read with empty sides, full ranges and signed bounds, without contradiction. Look at the new use of `eq_expr ~strict:false` in the subtyping rule of arrays (typing.ml).
- **#163** ✅ merge: the compiler is no longer quadratic, the code is the same.
- **#164** ✅ merge: third review: the test is made at the use, about 70 attacks refused
- **#165** 👀 look first: new syntax: the sign `ꜝ` after an arrow. Say if you like it.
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
- **#178** ✅ merge: arrays: the functions on the bounds do not mix the elements. Only `repr.ml`.
- **#179** 👀 look first: the collector: a thread waits for the copies of the others only if it may have seen one. Read the reason in the text of the PR.
- **#180** 👀 look first: the sockets: the types of the functions of C are axioms, and the code in C for Windows is long.
- **#182** 👀 look first: the flow of a term that is executed but not typed: refused by the compiler when it is not known, instead of a crash.
- **#183** 👀 look first: the collector: a list being built after a collection is not promoted block by block. Read `publish` and its three calls.
- **#184** 👀 look first: the collector: the minor collections never wait. Read `doubt`: the values given to the other threads.
- **#185** 👀 look first: the scheduler, in PML: the names and the way `out` is given from call to call.
- **#186** ✅ merge: no loop and no proof of false in 900 attacks. A lost case was found, and is corrected.
- **#187** ✅ merge: benchmarks only.
- **#188** 👀 look first: the collector: read `pml_call_c`, 12 lines.
- **#189** 👀 look first: `is_break` in three places of `typing.ml`, and the wait of `parallel.ml`.
- **#190** ✅ merge: benchmarks only.
- **#191** 👀 look first: the scheduler: read `next`, and `c_expect` in `lib/poll.pml`.
- **#192** 👀 look first: the proof of the scheduler: read the statements of `lib/scheduler.pml`, and the loop `run_from`.
- **#193** 👀 look first: `wait_for` in `lib/tasks.pml`, and the statement of `awaited_ready`.
- **#194** ✅ merge: a translation in the parser: the kernel does not change.
- **#195** 👀 look first: the compiler: read `split_choices` in `link.ml`. An important bug.
- **#196** ✅ merge: a translation in the parser; the statements of `lib` are the same, with `¬`.
- **#197** ✅ merge: a translation in the parser: a number becomes a test.
- **#198** ✅ merge: names and commands are told apart by what follows: see `is_command` in `parser.ml`.
- **#199** ✅ merge: the book only.
- **#200** ✅ merge: only the script of the stress test: `lib` is compiled once before the parallel tests.
- **#201** 👀 look first: the C code of `c_start` and `c_ask`: this is what is not proved. One type of address, of 128 bits.
- **#202** ✅ merge: one line of `lib/bool.pml`. A question on typing in the PR.
- **#203** 👀 look first: the parser in `lib/http.pml`: is the grammar the one of the standard? Nothing is proved yet.
- **#204** 👀 look first: two lines in `temporal.ml`: the shape of an array is not needed any more. The conditions on what is read later are the same.
- **#205** ✅ merge: reviewed: about 60 addresses, none leaves the directory except by a link. A pipe blocked the server: corrected in #224.
- **#206** 👀 look first: `lib/scheduler.pml`: the reason given to a task, and `expire`. That `soon` is the earliest time is not proved.
- **#207** 👀 look first: `lib/date.pml` is compared with Python, not proved. The redirection keeps the path as it was received.
- **#208** ✅ merge: the header is read with a connection that has a last date; two lines in the server.
- **#209** ✅ merge: reviewed: 11 programs and 76 random ones, nothing compiled wrong. 15 lines in `typing.ml` add a note to the flow graph: a wrong note would give a wrong program.
- **#210** ✅ merge: the same dates as Python for 5000 values.
- **#211** 👀 look first: `part_of`: its type says that the part is in the file.
- **#212** 👀 look first: two sizes in a request are refused; the body is in memory, at most `max_body`.
- **#213** 👀 look first: `worker` in `lib/http_server.pml`: a scheduler inside `parallel`, under `delim`.
- **#214** ✅ merge: reviewed: 7 programs and 567 random functions, about 2000 changes in the body of a `save`, nothing compiled wrong. Not tried: arrays of records, `save` in `array_init`.
- **#215** ✅ merge: reviewed: 34 programs that try to read the old contents of the buffer: refused, or the right result. But a task that reads `out.buffer` after a wait is accepted: see #219.
- **#216** 👀 look first: `c_send_file`, and SIGPIPE which is ignored by a server.
- **#217** ✅ merge: a thread stops when no client comes; the test uses four threads.
- **#218** ✅ merge: one more millisecond for each byte of the body.
- **#219** ✅ merge: reviewed: a client could get the body of another one (the start of a line was read again in the shared buffer after a wait); corrected, with a test of two clients. 9000 random runs against another parser: nothing else that is dangerous.
- **#220** 👀 look first: reviewed, then corrected: a client that never waits, a thread that accepts nobody any more, and the clients that came before the stop. To read again: `closing` goes from task to task with the buffer.
- **#221** ✅ merge: `move_get` says all, and no axiom is new.
- **#222** ✅ merge: stricter names, without any cost.
- **#223** ✅ merge: the type of `array_merge` says all: the list of the result is the merge of the lists. No axiom is new.
- **#224** ✅ merge: `open_regular` never waits; 503 when there are too many open files.
- **#225** 👀 look first: `par_merge_part` in `lib/array_par_merge.pml`: the tasks write in parts that the types separate. The cut is found without a proof, then verified.
- **#226** 👀 look first: `send_both` and `fill_and_send` in `lib/http_server.pml`: a small file is read in the buffer after the header. An independent review found nothing wrong.
- **#227** 👀 look first: `src/compiler/runtime/interrupt.c`, 70 lines. The signal calls a function of C given by PML, with a lock. An independent review found two defects, which are fixed.
- **#228** ✅ merge: a wait does not count for a client: the programs that never ended on macOS.
- **#229** 👀 look first: `apart` in `temporal.ml`, 9 lines: two parts of the same cut. Five programs try to deceive it.
- **#230** ✅ merge: the type of `array_par_sort` says all: the list of the result is `isort` of the list. No axiom is new.
- **#231** ✅ merge: the type of `array_par_init` says all: the result is the array of `init`. No axiom is new.
- **#232** 👀 look first: `temporal.ml`, 10 lines: an old defect gave wrong results, with a cut in a recursive function. An independent review found no other program.
- **#233** ✅ merge: a table is a matrix of `lib/matrix.pml`, and the three laws are proved. No axiom is new.
- **#234** ✅ merge: the same proofs, with a machine integer for the size. `index_fold` is a loop on the indexes.
- **#235** ✅ merge: `path_start` in `lib/http.pml`, 7 lines: `GET http://host/path`.
- **#236** 👀 look first: `set_interrupt` in `interrupt.c` forgets only the stop that is given. The new clients are refused, on Linux only.
- **#237** ✅ merge: names in one proof, which takes half of the time.
- **#238** 👀 look first: the C code of `names_in` in `lib/directory.pml`, for Unix and for Windows.
- **#239** ✅ merge: 3 lines in `src/pml.ml`: `<>` between two positions stopped `pml`.
- **#240** ✅ merge: `pause` in `lib/tasks.pml`, and `is_full` in `lib/socket.pml`.
- **#241** 👀 look first: `lib/bignat_laws.pml`: the statements of the laws. No axiom is new.
- **#242** 👀 look first: `Env.current`: `open` and `close` count for the definitions of the other files. On `master`, 7 lines with the tables that exist: see `latest`.
- **#243** 👀 look first: `GNUmakefile`: what `make install` writes, and where.
- **#244** 👀 look first: `lib/shader.pml`: the type `shader`, and the law of a layout.
- **#245** ✅ merge: files that move to PMLHttp.
- **#246** ✅ merge: `lib/x11.pml` follows the document of X11.
- **#247** 👀 look first: `lib/scene.pml`: a click is on the object that is seen.
- **#248** ✅ merge: `lib/wayland.pml`, then the type `app`, which #253 changes.
- **#249** 👀 look first: the C code in `lib/window_windows.h` and `lib/window_macos.h`, and 9 lines in `main.c`.
- **#250** ✅ merge: strings are one token of pacomb.
- **#251** 👀 look first: `Put_all` in `src/compiler/llvm.ml`: long arrays of numbers are data.
- **#252** ✅ merge: `lib/font.pml` and `lib/drawing.pml`. The fonts are written by a program.
- **#253** 👀 look first: `lib/control.pml`: the type `control`, and `button_law`. This is the base of all the interface.
- **#254** ✅ merge: `tools/unicode.pml` and `lib/unicode.pml`.
- **#255** 👀 look first: `lib/event.pml`: the type of the keys.
- **#256** ✅ merge: a test.
- **#257** ✅ merge: `draggable` in `lib/control.pml`.
- **#258** 👀 look first: `loop` and `loop_body` in `lib/shader.pml`: why a loop always ends.
- **#259** ✅ merge: pictures in parallel.
- **#260** ✅ merge: sin, cos, exp, log in PML.
- **#261** 👀 look first: `type_of` in `src/compiler/repr.ml`: where the type of an integer is, for a field that has several ones.
- **#262** ✅ merge: one option of a pass of LLVM.
- **#263** 👀 look first: `lib/card.pml`: how a scene goes to the card. `lib/card.h` is the C part.
- **#264** 👀 look first: `lib/space.pml`: `trace_step` is the loop, and `space_law` the law of the variables.
- **#265** 👀 look first: `with_dialog` and `dialog_law` in `lib/dialog.pml`.
- **#266** 👀 look first: `examples/dandelin_proof.pml`: the statement (`touches`, `on_section`). `clock` in `lib/app.pml`.
- **#267** ✅ merge: `lib/scroll.pml`: a slider, a rail and a list.
- **#268** ✅ merge: `Memo` in `src/kernel/erase.ml`.
- **#269** ✅ merge: a type for the copies in `lib/file.pml`.
- **#270** 👀 look first: `recent` and `give` in `src/compiler/temporal.ml`: why the result is the same.
- **#271** 👀 look first: `effects` in `lib/app.pml`, and `saved_law` in `examples/files.pml`.
- **#272** 👀 look first: `useful` in `src/compiler/temporal.ml`: the points that are not analysed any more. The code of PMLSurf is the same before and after.
- **#273** ✅ merge: Two cases in `remove_structures`.
- **#274** 👀 look first: `put_picture` in `lib/drawing.pml`, and the second buffer in `lib/card.h`.
- **#275** 👀 look first: `react_menu` and `menu_law` in `lib/menu.pml`.
- **#276** ✅ merge: `ending` in `lib/app.pml`.
- **#277** 👀 look first: `move_law` and `draw_spans` in `lib/editor.pml`, `react_split` in `lib/split.pml`.
- **#278** 👀 look first: `writes` in `lib/control.pml`, `use_shortcut` in `lib/app.pml`, `undo_law` in `lib/edit.pml`.
- **#279** 👀 look first: `shine` in `lib/scene.pml`, and the layers in `lib/card.h`.
- **#280** 👀 look first: `fixpoint` in `src/compiler/compile.ml`: it goes down instead of up.
- **#281** ✅ merge: noms des appels dans les arguments des lemmes ; lib vérifiée en 232 s au lieu de 371 s
- **#282** ✅ merge: arbres et tables, prouvés
- **#283** ✅ merge: le clavier dans les listes, arbres et tables
- **#284** 👀 look first: le dernier commit seulement : le flot des tableaux et des types inconnus

## Branches to delete

No open PR uses them. Then `git fetch --prune` removes the local copies of their names.

Merged in master:

```sh
git push origin --delete \
  compiler/auto-time \
  compiler/file-times \
  compiler/parallel \
  compiler/temporal \
  examples/scheduler \
  fix/arrow-inclusion \
  fix/check-for \
  fix/deep-rollback \
  fix/imported-values \
  fix/lazy-application \
  fix/lost-effect \
  fix/occur-check \
  fix/positivity \
  fix/size-change \
  fix/try-eval \
  fix/weak-application
```

Without a PR, so not in these commands: `bench/pi-blocks`, `check_sub`, `compiler/special`, `compiler/update-proof`, `debug/float-string`, `draft/grammars`, `fix/close-copies`, `fix/temporal-speed`, `gc/wait-stats`.

## Local branches

The ones that are not on GitHub:

```sh
git fetch --prune
comm -23 <(git for-each-ref --format='%(refname:lstrip=2)' refs/heads | sort) \
         <(git for-each-ref --format='%(refname:lstrip=3)' refs/remotes/origin | sort)
```

To delete them, add `| xargs git branch -d` from an up-to-date `master`. Git keeps the ones
that are not merged; `git branch -D NAME` deletes one of them anyway.
