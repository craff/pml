# PRs to review

In this order. Each one only shows its own changes, compared to its base.

| | PR | Title | Base | Lines |
|---|---|---|---|---|
| 1 | [#39](https://github.com/craff/pml/pull/39) | update r t : écrire dans l'ancien enregistrement | `compiler/temporal` | +314 −66 |
| 2 | [#41](https://github.com/craff/pml/pull/41) | Compile l'axiome du choix | `compiler/update` (#39) | +656 −39 |
| 3 | [#43](https://github.com/craff/pml/pull/43) | Efface les preuves du code compilé | `compiler/clock` (#41) | +189 −41 |
| 4 | [#44](https://github.com/craff/pml/pull/44) | Efface les appels sans effet dont le résultat ne sert pas | `compiler/erase` (#43) | +154 −11 |
| 5 | [#46](https://github.com/craff/pml/pull/46) | Entiers machine : uint64 dans le noyau et l'interprète | `compiler/pure-calls` (#44) | +635 −19 |
| 6 | [#47](https://github.com/craff/pml/pull/47) | Compiler uint64 | `int/uint64` (#46) | +236 −36 |
| 7 | [#48](https://github.com/craff/pml/pull/48) | Tailles et numéro du constructeur dans l'entête | `compiler/uint64` (#47) | +106 −126 |
| 8 | [#49](https://github.com/craff/pml/pull/49) | Champs bruts pour les entiers machine | `compiler/header` (#48) | +333 −66 |
| 9 | [#50](https://github.com/craff/pml/pull/50) | Arguments et résultats bruts pour les entiers machine | `compiler/raw-fields` (#49) | +260 −97 |
| 10 | [#51](https://github.com/craff/pml/pull/51) | Entiers bruts dans le code polymorphe : deux registres et un masque | `compiler/raw-args` (#50) | +624 −238 |
| 11 | [#52](https://github.com/craff/pml/pull/52) | Entiers machine de 8 à 64 bits, signés et non signés | `compiler/mixed` (#51) | +596 −76 |
| 12 | [#53](https://github.com/craff/pml/pull/53) | Petits champs dans l'entête des blocs | `int/sizes` (#52) | +351 −71 |
| 13 | [#54](https://github.com/craff/pml/pull/54) | repr dans l'entête pour les listes et les arbres polymorphes | `compiler/small-fields` (#53) | +393 −99 |
| 14 | [#55](https://github.com/craff/pml/pull/55) | Tableaux dans le noyau et l'interprète | `compiler/repr` (#54) | +442 −22 |
| 15 | [#56](https://github.com/craff/pml/pull/56) | Compilation des tableaux | `int/arrays` (#55) | +929 −16 |
| 16 | [#57](https://github.com/craff/pml/pull/57) | Recherche dichotomique et maximum dans les tableaux, prouvés | `compiler/arrays` (#56) | +518 −0 |
| 17 | [#58](https://github.com/craff/pml/pull/58) | Type des index en paramètre des tableaux | `examples/arrays` (#57) | +711 −260 |
| 18 | [#59](https://github.com/craff/pml/pull/59) | Continuation appelée par une fonction qui n'alloue pas | `int/array-index` (#58) | +8 −1 |
| 19 | [#60](https://github.com/craff/pml/pull/60) | Adresses de champs gardées pendant un appel | `fix/restore-allocation` (#59) | +91 −17 |
| 20 | [#61](https://github.com/craff/pml/pull/61) | Mise à jour des tableaux en place | `fix/derived-addresses` (#60) | +165 −30 |
| 21 | [#62](https://github.com/craff/pml/pull/62) | Tri stable des tableaux, prouvé | `compiler/array-update` (#61) | +1531 −56 |
| 22 | [#63](https://github.com/craff/pml/pull/63) | Échec d'une preuve en temps exponentiel | `examples/array-sort` (#62) | +37 −6 |
| 23 | [#64](https://github.com/craff/pml/pull/64) | Charge des threads d'un programme, avec le nom des tâches | `examples/array-sort` (#62) | +169 −13 |
| 24 | [#65](https://github.com/craff/pml/pull/65) | Benchmarks : fold et tri fusion parallèles | `bench/trace` (#64) | +206 −0 |
| 25 | [#66](https://github.com/craff/pml/pull/66) | Les tas mineurs de tous les threads tiennent dans le cache partagé | `bench/parallel-sort` (#65) | +18 −1 |
| 26 | [#67](https://github.com/craff/pml/pull/67) | Les gros tableaux sont alloués dans le tas majeur | `gc/shared-cache` (#66) | +88 −8 |
| 27 | [#68](https://github.com/craff/pml/pull/68) | Retirer les copies de variables inutiles | `gc/big-arrays` (#67) | +1 −0 |
| 28 | [#70](https://github.com/craff/pml/pull/70) | Littéraux pour les caractères et les chaînes | `compiler/unused-copies` (#68) | +247 −15 |
| 29 | [#71](https://github.com/craff/pml/pull/71) | Tableaux remplis après leur création : concat et sub en PML | `lib/strings` (#70) | +441 −23 |
| 30 | [#72](https://github.com/craff/pml/pull/72) | Écrire dans un tableau sans test à chaque tour | `lib/array-new` (#71) | +325 −22 |
| 31 | [#73](https://github.com/craff/pml/pull/73) | Vectoriser les boucles sur les tableaux | `compiler/resolve` (#72) | +5 −1 |
| 32 | [#74](https://github.com/craff/pml/pull/74) | Copier dans un tableau existant : array_blit | `compiler/vectorize` (#73) | +56 −32 |
| 33 | [#75](https://github.com/craff/pml/pull/75) | Une case écrite plusieurs fois n'est qu'une fois dans la liste du GC mineur | `lib/array-blit` (#74) | +91 −5 |
| 34 | [#76](https://github.com/craff/pml/pull/76) | Pas de recherche de cycle à l'ajout d'un tableau littéral | `gc/written-fields` (#75) | +16 −9 |
| 35 | [#77](https://github.com/craff/pml/pull/77) | Fusion de deux tableaux dans un tableau non initialisé | `kernel/array-cycle` (#76) | +149 −19 |
| 36 | [#79](https://github.com/craff/pml/pull/79) | Morceaux de tableaux, modifiables séparément | `bench/merge-new` (#77) | +600 −116 |
| 37 | [#80](https://github.com/craff/pml/pull/80) | Mises à jour en place dans une tâche | `lib/array-split` (#79) | +133 −12 |
| 38 | [#81](https://github.com/craff/pml/pull/81) | Fusion parallèle de tableaux | `compiler/task-update` (#80) | +230 −8 |
| 39 | [#82](https://github.com/craff/pml/pull/82) | Ne pas passer les arguments inutilisés | `bench/parallel-merge` (#81) | +49 −5 |
| 40 | [#85](https://github.com/craff/pml/pull/85) | Note sur la variance | `compiler/unused-args` (#82) | +15 −0 |
| 41 | [#87](https://github.com/craff/pml/pull/87) | Découpage de compile.ml et de runtime.c | `doc/variance` (#85) | +4883 −4864 |
| 42 | [#88](https://github.com/craff/pml/pull/88) | GC mineur : promouvoir tout de suite quand beaucoup de blocs survivent | `compiler/split` (#87) | +61 −12 |
| 43 | [#89](https://github.com/craff/pml/pull/89) | Benchmarks : tri fusion de listes en place | `gc/promote-early` (#88) | +170 −0 |
| 44 | [#90](https://github.com/craff/pml/pull/90) | Benchmarks : tri de listes comparé à OCaml | `bench/sort-in-place` (#89) | +164 −0 |
| 45 | [#91](https://github.com/craff/pml/pull/91) | Mise à jour d'un bloc du tas mineur d'un autre thread | `bench/list-sort` (#90) | +10 −2 |
| 46 | [#92](https://github.com/craff/pml/pull/92) | update young r t | `fix/foreign-update` (#91) | +211 −14 |
| 47 | [#93](https://github.com/craff/pml/pull/93) | Appels terminaux modulo constructeur | `compiler/update-young` (#92) | +367 −37 |
| 48 | [#94](https://github.com/craff/pml/pull/94) | Benchmarks en PML, OCaml et C | `compiler/tail-mod-cons` (#93) | +607 −17 |
| 49 | [#95](https://github.com/craff/pml/pull/95) | Valeurs calculées à la compilation | `bench/with-c` (#94) | +498 −81 |
| 50 | [#96](https://github.com/craff/pml/pull/96) | Récursion sur les entiers machine | `compiler/constants` (#95) | +133 −90 |
| 51 | [#97](https://github.com/craff/pml/pull/97) | Annotations sur le code produit | `lib/sized64` (#96) | +380 −85 |
| 52 | [#98](https://github.com/craff/pml/pull/98) | Parallel programs in the comparison, with OCaml 5 and C | `compiler/annotations` (#97) | +533 −47 |
| 53 | [#99](https://github.com/craff/pml/pull/99) | The minor heap is doubled when the collections cost too much | `bench/compare-parallel` (#98) | +12 −33 |
| 54 | [#100](https://github.com/craff/pml/pull/100) | One bounds test for each index in fannkuch | `gc/heap-growth` (#99) | +12 −4 |
| 55 | [#101](https://github.com/craff/pml/pull/101) | The operations on arrays are copied at each application | `bench/fannkuch-bounds` (#100) | +98 −17 |
| 56 | [#102](https://github.com/craff/pml/pull/102) | Parallel programs of Sandmark, and arrays without bounds tests | `compiler/array-copies` (#101) | +588 −1 |
| 57 | [#103](https://github.com/craff/pml/pull/103) | Higher order functions are copied at each application | `bench/sandmark` (#102) | +324 −69 |
| 58 | [#104](https://github.com/craff/pml/pull/104) | Matrices in a single array, which change in place | `compiler/hof-copies` (#103) | +345 −22 |
| 59 | [#105](https://github.com/craff/pml/pull/105) | A function given as an argument does not read its variables after the call | `lib/matrix` (#104) | +262 −54 |
| 60 | [#106](https://github.com/craff/pml/pull/106) | Pairs and constructors are returned in registers when they are only read | `compiler/local-closures` (#105) | +354 −57 |
| 61 | [#107](https://github.com/craff/pml/pull/107) | update dans un arbre : quels champs du nœud sont relus | `compiler/unboxed-results` (#106) | +259 −17 |
| 62 | [#108](https://github.com/craff/pml/pull/108) | Écritures en place moins chères | `compiler/nested-fields` (#107) | +8 −2 |
| 63 | [#109](https://github.com/craff/pml/pull/109) | bench : arbre rouge-noir qui réutilise ses nœuds | `compiler/cheap-writes` (#108) | +113 −0 |
| 64 | [#110](https://github.com/craff/pml/pull/110) | update : valeurs cachées dans un tableau ou une application partielle | `bench/rbtree-place` (#109) | +235 −21 |
| 65 | [#112](https://github.com/craff/pml/pull/112) | The old record of an update is used, and captured by the closures | `compiler/hidden-aliases` (#110) | +79 −10 |
| 66 | [#113](https://github.com/craff/pml/pull/113) | Eight numbers in registers instead of four | `compiler/old-record` (#112) | +7 −7 |
| 67 | [#114](https://github.com/craff/pml/pull/114) | Floating point numbers: float32 and float64 | `compiler/more-registers` (#113) | +1014 −28 |
| 68 | [#115](https://github.com/craff/pml/pull/115) | Operations on the bits of the machine integers | `float/types` (#114) | +138 −2 |
| 69 | [#116](https://github.com/craff/pml/pull/116) | Floating point numbers from and to strings | `int/bits` (#115) | +1200 −0 |
| 70 | [#117](https://github.com/craff/pml/pull/117) | bench: the parallel programs of Sandmark with floating point numbers | `float/strings` (#116) | +409 −24 |
| 71 | [#118](https://github.com/craff/pml/pull/118) | Un fil sans tâche attend un peu avant de s'endormir | `bench/sandmark-floats` (#117) | +31 −4 |
| 72 | [#119](https://github.com/craff/pml/pull/119) | par_fold : compteur entier machine | `runtime/spin` (#118) | +8 −8 |
| 73 | [#111](https://github.com/craff/pml/pull/111) | A lazy value may be applied without force | `master` | +18 −2 |

## Branches to delete

No open PR uses them. Then `git fetch --prune` removes the local copies of their names.

Without a PR, so not in these commands: `bench/pi-blocks`, `check_sub`, `compiler/special`, `compiler/update-proof`, `float/axioms`.

## Local branches

The ones that are not on GitHub:

```sh
git fetch --prune
comm -23 <(git for-each-ref --format='%(refname:lstrip=2)' refs/heads | sort) \
         <(git for-each-ref --format='%(refname:lstrip=3)' refs/remotes/origin | sort)
```

To delete them, add `| xargs git branch -d` from an up-to-date `master`. Git keeps the ones
that are not merged; `git branch -D NAME` deletes one of them anyway.
