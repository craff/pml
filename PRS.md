# PRs to review

In this order. Each one only shows its own changes, compared to its base.

| | PR | Title | Base | Lines |
|---|---|---|---|---|
| 1 | [#40](https://github.com/craff/pml/pull/40) | Ramsey avec un ultrafiltre donné par l'axiome du choix | `master` | +546 −20 |
| 2 | [#36](https://github.com/craff/pml/pull/36) | Threads légers : plusieurs piles par thread | `master` | +449 −183 |
| 3 | [#38](https://github.com/craff/pml/pull/38) | Analyse temporelle : quels enregistrements peuvent être mutés | `parallel/lwt` (#36) | +1100 −354 |
| 4 | [#39](https://github.com/craff/pml/pull/39) | update r t : écrire dans l'ancien enregistrement | `compiler/temporal` (#38) | +314 −66 |
| 5 | [#41](https://github.com/craff/pml/pull/41) | Compile l'axiome du choix | `compiler/update` (#39) | +656 −39 |
| 6 | [#43](https://github.com/craff/pml/pull/43) | Efface les preuves du code compilé | `compiler/clock` (#41) | +189 −41 |
| 7 | [#44](https://github.com/craff/pml/pull/44) | Efface les appels sans effet dont le résultat ne sert pas | `compiler/erase` (#43) | +154 −11 |
| 8 | [#46](https://github.com/craff/pml/pull/46) | Entiers machine : uint64 dans le noyau et l'interprète | `compiler/pure-calls` (#44) | +635 −19 |
| 9 | [#47](https://github.com/craff/pml/pull/47) | Compiler uint64 | `int/uint64` (#46) | +236 −36 |
| 10 | [#48](https://github.com/craff/pml/pull/48) | Tailles et numéro du constructeur dans l'entête | `compiler/uint64` (#47) | +106 −126 |
| 11 | [#49](https://github.com/craff/pml/pull/49) | Champs bruts pour les entiers machine | `compiler/header` (#48) | +333 −66 |
| 12 | [#50](https://github.com/craff/pml/pull/50) | Arguments et résultats bruts pour les entiers machine | `compiler/raw-fields` (#49) | +260 −97 |
| 13 | [#51](https://github.com/craff/pml/pull/51) | Entiers bruts dans le code polymorphe : deux registres et un masque | `compiler/raw-args` (#50) | +624 −238 |
| 14 | [#52](https://github.com/craff/pml/pull/52) | Entiers machine de 8 à 64 bits, signés et non signés | `compiler/mixed` (#51) | +596 −76 |
| 15 | [#53](https://github.com/craff/pml/pull/53) | Petits champs dans l'entête des blocs | `int/sizes` (#52) | +351 −71 |
| 16 | [#54](https://github.com/craff/pml/pull/54) | repr dans l'entête pour les listes et les arbres polymorphes | `compiler/small-fields` (#53) | +393 −99 |
| 17 | [#55](https://github.com/craff/pml/pull/55) | Tableaux dans le noyau et l'interprète | `compiler/repr` (#54) | +442 −22 |
| 18 | [#56](https://github.com/craff/pml/pull/56) | Compilation des tableaux | `int/arrays` (#55) | +929 −16 |
| 19 | [#57](https://github.com/craff/pml/pull/57) | Recherche dichotomique et maximum dans les tableaux, prouvés | `compiler/arrays` (#56) | +518 −0 |
| 20 | [#58](https://github.com/craff/pml/pull/58) | Type des index en paramètre des tableaux | `examples/arrays` (#57) | +711 −260 |
| 21 | [#59](https://github.com/craff/pml/pull/59) | Continuation appelée par une fonction qui n'alloue pas | `int/array-index` (#58) | +8 −1 |
| 22 | [#60](https://github.com/craff/pml/pull/60) | Adresses de champs gardées pendant un appel | `fix/restore-allocation` (#59) | +91 −17 |
| 23 | [#61](https://github.com/craff/pml/pull/61) | Mise à jour des tableaux en place | `fix/derived-addresses` (#60) | +165 −30 |
| 24 | [#62](https://github.com/craff/pml/pull/62) | Tri stable des tableaux, prouvé | `compiler/array-update` (#61) | +1531 −56 |
| 25 | [#63](https://github.com/craff/pml/pull/63) | Échec d'une preuve en temps exponentiel | `examples/array-sort` (#62) | +37 −6 |
| 26 | [#64](https://github.com/craff/pml/pull/64) | Charge des threads d'un programme, avec le nom des tâches | `examples/array-sort` (#62) | +169 −13 |
| 27 | [#65](https://github.com/craff/pml/pull/65) | Benchmarks : fold et tri fusion parallèles | `bench/trace` (#64) | +206 −0 |
| 28 | [#66](https://github.com/craff/pml/pull/66) | Les tas mineurs de tous les threads tiennent dans le cache partagé | `bench/parallel-sort` (#65) | +18 −1 |
| 29 | [#67](https://github.com/craff/pml/pull/67) | Les gros tableaux sont alloués dans le tas majeur | `gc/shared-cache` (#66) | +88 −8 |
| 30 | [#68](https://github.com/craff/pml/pull/68) | Retirer les copies de variables inutiles | `gc/big-arrays` (#67) | +1 −0 |
| 31 | [#70](https://github.com/craff/pml/pull/70) | Littéraux pour les caractères et les chaînes | `compiler/unused-copies` (#68) | +247 −15 |
| 32 | [#71](https://github.com/craff/pml/pull/71) | Tableaux remplis après leur création : concat et sub en PML | `lib/strings` (#70) | +441 −23 |
| 33 | [#72](https://github.com/craff/pml/pull/72) | Écrire dans un tableau sans test à chaque tour | `lib/array-new` (#71) | +325 −22 |
| 34 | [#73](https://github.com/craff/pml/pull/73) | Vectoriser les boucles sur les tableaux | `compiler/resolve` (#72) | +5 −1 |
| 35 | [#74](https://github.com/craff/pml/pull/74) | Copier dans un tableau existant : array_blit | `compiler/vectorize` (#73) | +56 −32 |
| 36 | [#75](https://github.com/craff/pml/pull/75) | Une case écrite plusieurs fois n'est qu'une fois dans la liste du GC mineur | `lib/array-blit` (#74) | +91 −5 |
| 37 | [#76](https://github.com/craff/pml/pull/76) | Pas de recherche de cycle à l'ajout d'un tableau littéral | `gc/written-fields` (#75) | +16 −9 |
| 38 | [#77](https://github.com/craff/pml/pull/77) | Fusion de deux tableaux dans un tableau non initialisé | `kernel/array-cycle` (#76) | +149 −19 |
| 39 | [#79](https://github.com/craff/pml/pull/79) | Morceaux de tableaux, modifiables séparément | `bench/merge-new` (#77) | +600 −116 |
| 40 | [#80](https://github.com/craff/pml/pull/80) | Mises à jour en place dans une tâche | `lib/array-split` (#79) | +133 −12 |
| 41 | [#81](https://github.com/craff/pml/pull/81) | Fusion parallèle de tableaux | `compiler/task-update` (#80) | +230 −8 |
| 42 | [#82](https://github.com/craff/pml/pull/82) | Ne pas passer les arguments inutilisés | `bench/parallel-merge` (#81) | +49 −5 |
| 43 | [#85](https://github.com/craff/pml/pull/85) | Note sur la variance | `compiler/unused-args` (#82) | +15 −0 |
| 44 | [#87](https://github.com/craff/pml/pull/87) | Découpage de compile.ml et de runtime.c | `doc/variance` (#85) | +4883 −4864 |
| 45 | [#88](https://github.com/craff/pml/pull/88) | GC mineur : promouvoir tout de suite quand beaucoup de blocs survivent | `compiler/split` (#87) | +61 −12 |
| 46 | [#89](https://github.com/craff/pml/pull/89) | Benchmarks : tri fusion de listes en place | `gc/promote-early` (#88) | +170 −0 |
| 47 | [#90](https://github.com/craff/pml/pull/90) | Benchmarks : tri de listes comparé à OCaml | `bench/sort-in-place` (#89) | +164 −0 |
| 48 | [#91](https://github.com/craff/pml/pull/91) | Mise à jour d'un bloc du tas mineur d'un autre thread | `bench/list-sort` (#90) | +10 −2 |
| 49 | [#92](https://github.com/craff/pml/pull/92) | update young r t | `fix/foreign-update` (#91) | +211 −14 |
| 50 | [#93](https://github.com/craff/pml/pull/93) | Appels terminaux modulo constructeur | `compiler/update-young` (#92) | +367 −37 |
| 51 | [#94](https://github.com/craff/pml/pull/94) | Benchmarks en PML, OCaml et C | `compiler/tail-mod-cons` (#93) | +590 −15 |
