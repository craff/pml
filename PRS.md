# PRs to review

In this order. Each one only shows its own changes, compared to its base.

| | PR | Title | Base | Lines |
|---|---|---|---|---|
| 1 | [#111](https://github.com/craff/pml/pull/111) | A lazy value may be applied without force | `master` | +18 −2 |
| 2 | [#120](https://github.com/craff/pml/pull/120) | Échec d'une preuve : ne pas refaire la recherche pour tous les types des arguments | `master` | +36 −1 |
| 3 | [#39](https://github.com/craff/pml/pull/39) | update r t : écrire dans l'ancien enregistrement | `master` | +314 −66 |
| 4 | [#41](https://github.com/craff/pml/pull/41) | Compile l'axiome du choix | `compiler/update` (#39) | +656 −39 |
| 5 | [#43](https://github.com/craff/pml/pull/43) | Efface les preuves du code compilé | `compiler/clock` (#41) | +189 −41 |
| 6 | [#44](https://github.com/craff/pml/pull/44) | Efface les appels sans effet dont le résultat ne sert pas | `compiler/erase` (#43) | +154 −11 |
| 7 | [#46](https://github.com/craff/pml/pull/46) | Entiers machine : uint64 dans le noyau et l'interprète | `compiler/pure-calls` (#44) | +635 −19 |
| 8 | [#47](https://github.com/craff/pml/pull/47) | Compiler uint64 | `int/uint64` (#46) | +236 −36 |
| 9 | [#48](https://github.com/craff/pml/pull/48) | Tailles et numéro du constructeur dans l'entête | `compiler/uint64` (#47) | +106 −126 |
| 10 | [#49](https://github.com/craff/pml/pull/49) | Champs bruts pour les entiers machine | `compiler/header` (#48) | +333 −66 |
| 11 | [#50](https://github.com/craff/pml/pull/50) | Arguments et résultats bruts pour les entiers machine | `compiler/raw-fields` (#49) | +260 −97 |
| 12 | [#51](https://github.com/craff/pml/pull/51) | Entiers bruts dans le code polymorphe : deux registres et un masque | `compiler/raw-args` (#50) | +624 −238 |
| 13 | [#52](https://github.com/craff/pml/pull/52) | Entiers machine de 8 à 64 bits, signés et non signés | `compiler/mixed` (#51) | +596 −76 |
| 14 | [#53](https://github.com/craff/pml/pull/53) | Petits champs dans l'entête des blocs | `int/sizes` (#52) | +351 −71 |
| 15 | [#54](https://github.com/craff/pml/pull/54) | repr dans l'entête pour les listes et les arbres polymorphes | `compiler/small-fields` (#53) | +393 −99 |
| 16 | [#55](https://github.com/craff/pml/pull/55) | Tableaux dans le noyau et l'interprète | `compiler/repr` (#54) | +442 −22 |
| 17 | [#56](https://github.com/craff/pml/pull/56) | Compilation des tableaux | `int/arrays` (#55) | +929 −16 |
| 18 | [#57](https://github.com/craff/pml/pull/57) | Recherche dichotomique et maximum dans les tableaux, prouvés | `compiler/arrays` (#56) | +518 −0 |
| 19 | [#58](https://github.com/craff/pml/pull/58) | Type des index en paramètre des tableaux | `examples/arrays` (#57) | +711 −260 |
| 20 | [#59](https://github.com/craff/pml/pull/59) | Continuation appelée par une fonction qui n'alloue pas | `int/array-index` (#58) | +8 −1 |
| 21 | [#60](https://github.com/craff/pml/pull/60) | Adresses de champs gardées pendant un appel | `fix/restore-allocation` (#59) | +91 −17 |
| 22 | [#61](https://github.com/craff/pml/pull/61) | Mise à jour des tableaux en place | `fix/derived-addresses` (#60) | +165 −30 |
| 23 | [#62](https://github.com/craff/pml/pull/62) | Tri stable des tableaux, prouvé | `compiler/array-update` (#61) | +1531 −56 |
| 24 | [#63](https://github.com/craff/pml/pull/63) | Échec d'une preuve en temps exponentiel | `examples/array-sort` (#62) | +37 −6 |
| 25 | [#64](https://github.com/craff/pml/pull/64) | Charge des threads d'un programme, avec le nom des tâches | `examples/array-sort` (#62) | +169 −13 |
| 26 | [#65](https://github.com/craff/pml/pull/65) | Benchmarks : fold et tri fusion parallèles | `bench/trace` (#64) | +206 −0 |
| 27 | [#66](https://github.com/craff/pml/pull/66) | Les tas mineurs de tous les threads tiennent dans le cache partagé | `bench/parallel-sort` (#65) | +18 −1 |
| 28 | [#67](https://github.com/craff/pml/pull/67) | Les gros tableaux sont alloués dans le tas majeur | `gc/shared-cache` (#66) | +88 −8 |
| 29 | [#68](https://github.com/craff/pml/pull/68) | Retirer les copies de variables inutiles | `gc/big-arrays` (#67) | +1 −0 |
| 30 | [#70](https://github.com/craff/pml/pull/70) | Littéraux pour les caractères et les chaînes | `compiler/unused-copies` (#68) | +247 −15 |
| 31 | [#71](https://github.com/craff/pml/pull/71) | Tableaux remplis après leur création : concat et sub en PML | `lib/strings` (#70) | +441 −23 |
| 32 | [#72](https://github.com/craff/pml/pull/72) | Écrire dans un tableau sans test à chaque tour | `lib/array-new` (#71) | +325 −22 |
| 33 | [#73](https://github.com/craff/pml/pull/73) | Vectoriser les boucles sur les tableaux | `compiler/resolve` (#72) | +5 −1 |
| 34 | [#74](https://github.com/craff/pml/pull/74) | Copier dans un tableau existant : array_blit | `compiler/vectorize` (#73) | +56 −32 |
| 35 | [#75](https://github.com/craff/pml/pull/75) | Une case écrite plusieurs fois n'est qu'une fois dans la liste du GC mineur | `lib/array-blit` (#74) | +91 −5 |
| 36 | [#76](https://github.com/craff/pml/pull/76) | Pas de recherche de cycle à l'ajout d'un tableau littéral | `gc/written-fields` (#75) | +16 −9 |
| 37 | [#77](https://github.com/craff/pml/pull/77) | Fusion de deux tableaux dans un tableau non initialisé | `kernel/array-cycle` (#76) | +149 −19 |
| 38 | [#79](https://github.com/craff/pml/pull/79) | Morceaux de tableaux, modifiables séparément | `bench/merge-new` (#77) | +600 −116 |
| 39 | [#80](https://github.com/craff/pml/pull/80) | Mises à jour en place dans une tâche | `lib/array-split` (#79) | +133 −12 |
| 40 | [#81](https://github.com/craff/pml/pull/81) | Fusion parallèle de tableaux | `compiler/task-update` (#80) | +230 −8 |
| 41 | [#82](https://github.com/craff/pml/pull/82) | Ne pas passer les arguments inutilisés | `bench/parallel-merge` (#81) | +49 −5 |
| 42 | [#85](https://github.com/craff/pml/pull/85) | Note sur la variance | `compiler/unused-args` (#82) | +15 −0 |
| 43 | [#87](https://github.com/craff/pml/pull/87) | Découpage de compile.ml et de runtime.c | `doc/variance` (#85) | +4883 −4864 |
| 44 | [#88](https://github.com/craff/pml/pull/88) | GC mineur : promouvoir tout de suite quand beaucoup de blocs survivent | `compiler/split` (#87) | +61 −12 |
| 45 | [#89](https://github.com/craff/pml/pull/89) | Benchmarks : tri fusion de listes en place | `gc/promote-early` (#88) | +170 −0 |
| 46 | [#90](https://github.com/craff/pml/pull/90) | Benchmarks : tri de listes comparé à OCaml | `bench/sort-in-place` (#89) | +164 −0 |
| 47 | [#91](https://github.com/craff/pml/pull/91) | Mise à jour d'un bloc du tas mineur d'un autre thread | `bench/list-sort` (#90) | +10 −2 |
| 48 | [#92](https://github.com/craff/pml/pull/92) | update young r t | `fix/foreign-update` (#91) | +211 −14 |
| 49 | [#93](https://github.com/craff/pml/pull/93) | Appels terminaux modulo constructeur | `compiler/update-young` (#92) | +367 −37 |
| 50 | [#94](https://github.com/craff/pml/pull/94) | Benchmarks en PML, OCaml et C | `compiler/tail-mod-cons` (#93) | +607 −17 |
| 51 | [#95](https://github.com/craff/pml/pull/95) | Valeurs calculées à la compilation | `bench/with-c` (#94) | +498 −81 |
| 52 | [#96](https://github.com/craff/pml/pull/96) | Récursion sur les entiers machine | `compiler/constants` (#95) | +133 −90 |
| 53 | [#97](https://github.com/craff/pml/pull/97) | Annotations sur le code produit | `lib/sized64` (#96) | +380 −85 |
| 54 | [#98](https://github.com/craff/pml/pull/98) | Parallel programs in the comparison, with OCaml 5 and C | `compiler/annotations` (#97) | +533 −47 |
| 55 | [#99](https://github.com/craff/pml/pull/99) | The minor heap is doubled when the collections cost too much | `bench/compare-parallel` (#98) | +12 −33 |
| 56 | [#100](https://github.com/craff/pml/pull/100) | One bounds test for each index in fannkuch | `gc/heap-growth` (#99) | +12 −4 |
| 57 | [#101](https://github.com/craff/pml/pull/101) | The operations on arrays are copied at each application | `bench/fannkuch-bounds` (#100) | +98 −17 |
| 58 | [#102](https://github.com/craff/pml/pull/102) | Parallel programs of Sandmark, and arrays without bounds tests | `compiler/array-copies` (#101) | +588 −1 |
| 59 | [#103](https://github.com/craff/pml/pull/103) | Higher order functions are copied at each application | `bench/sandmark` (#102) | +324 −69 |
| 60 | [#104](https://github.com/craff/pml/pull/104) | Matrices in a single array, which change in place | `compiler/hof-copies` (#103) | +345 −22 |
| 61 | [#105](https://github.com/craff/pml/pull/105) | A function given as an argument does not read its variables after the call | `lib/matrix` (#104) | +262 −54 |
| 62 | [#106](https://github.com/craff/pml/pull/106) | Pairs and constructors are returned in registers when they are only read | `compiler/local-closures` (#105) | +354 −57 |
| 63 | [#107](https://github.com/craff/pml/pull/107) | update dans un arbre : quels champs du nœud sont relus | `compiler/unboxed-results` (#106) | +259 −17 |
| 64 | [#108](https://github.com/craff/pml/pull/108) | Écritures en place moins chères | `compiler/nested-fields` (#107) | +8 −2 |
| 65 | [#109](https://github.com/craff/pml/pull/109) | bench : arbre rouge-noir qui réutilise ses nœuds | `compiler/cheap-writes` (#108) | +113 −0 |
| 66 | [#110](https://github.com/craff/pml/pull/110) | update : valeurs cachées dans un tableau ou une application partielle | `bench/rbtree-place` (#109) | +235 −21 |
| 67 | [#112](https://github.com/craff/pml/pull/112) | The old record of an update is used, and captured by the closures | `compiler/hidden-aliases` (#110) | +79 −10 |
| 68 | [#113](https://github.com/craff/pml/pull/113) | Eight numbers in registers instead of four | `compiler/old-record` (#112) | +7 −7 |
| 69 | [#114](https://github.com/craff/pml/pull/114) | Floating point numbers: float32 and float64 | `compiler/more-registers` (#113) | +1014 −28 |
| 70 | [#115](https://github.com/craff/pml/pull/115) | Operations on the bits of the machine integers | `float/types` (#114) | +138 −2 |
| 71 | [#116](https://github.com/craff/pml/pull/116) | Floating point numbers from and to strings | `int/bits` (#115) | +1200 −0 |
| 72 | [#117](https://github.com/craff/pml/pull/117) | bench: the parallel programs of Sandmark with floating point numbers | `float/strings` (#116) | +409 −24 |
| 73 | [#118](https://github.com/craff/pml/pull/118) | Un fil sans tâche attend un peu avant de s'endormir | `bench/sandmark-floats` (#117) | +31 −4 |
| 74 | [#119](https://github.com/craff/pml/pull/119) | par_fold : compteur entier machine | `runtime/spin` (#118) | +8 −8 |
| 75 | [#121](https://github.com/craff/pml/pull/121) | Résultat faux avec un seul fil : lire l'en-tête de la dernière copie d'un bloc | `bench/par-fold-counter` (#119) | +43 −21 |
| 76 | [#122](https://github.com/craff/pml/pull/122) | Flottants : axiomes, et l'erreur d'une addition est un flottant | `fix/moved-headers` (#121) | +796 −0 |
| 77 | [#123](https://github.com/craff/pml/pull/123) | Fast2Sum et 2Sum, avec leur preuve | `float/axioms` (#122) | +786 −4 |
| 78 | [#124](https://github.com/craff/pml/pull/124) | LU parallèle = LU séquentielle, au bit près | `float/two-sum` (#123) | +447 −17 |
| 79 | [#125](https://github.com/craff/pml/pull/125) | Sommes de flottants : somme simple et somme compensée, avec leur erreur | `proofs/matrix-change` (#124) | +779 −4 |
| 80 | [#126](https://github.com/craff/pml/pull/126) | Produit scalaire et produit matrice × vecteur, avec leur erreur | `float/sums` (#125) | +515 −41 |
| 81 | [#127](https://github.com/craff/pml/pull/127) | LU : ce que le programme calcule, et son erreur | `float/dot-product` (#126) | +524 −7 |

## Branches to delete

No open PR uses them. Then `git fetch --prune` removes the local copies of their names.

Merged in master:

```sh
git push origin --delete \
  compiler/temporal
```

Without a PR, so not in these commands: `bench/pi-blocks`, `check_sub`, `compiler/special`, `compiler/update-proof`, `debug/float-string`.

## Local branches

The ones that are not on GitHub:

```sh
git fetch --prune
comm -23 <(git for-each-ref --format='%(refname:lstrip=2)' refs/heads | sort) \
         <(git for-each-ref --format='%(refname:lstrip=3)' refs/remotes/origin | sort)
```

To delete them, add `| xargs git branch -d` from an up-to-date `master`. Git keeps the ones
that are not merged; `git branch -D NAME` deletes one of them anyway.
