# À relire par Christophe

Les endroits du noyau que seul un connaisseur de la théorie peut valider, les plus importants d'abord.
Les positions sont sur `latest`, et `tools/relire.py` les recalcule à chaque changement.
Écrit par un agent de review indépendant. Les numéros de la thèse (Lepigre 2017) et de TOPLAS (Lepigre et
Raffalli, *Practical Subtyping*) viennent de résumés : ils sont à contrôler.

Quand un endroit est relu, dis-le moi : je l'enlève d'ici.

## 1. Corrections en attente (#146 et #147)

### `check u for t` est `t` dans l'égalité syntaxique
<!-- src/kernel/compare.ml | (* [check u for t] is [t], as in the pool: in a type, nobody checks that [u] is equal. *) | | (_             , Repl(t2,_)    ) -> eq_expr e1 t2 -->
[`src/kernel/compare.ml`, lines 371 to 373](https://github.com/craff/pml/blob/latest/src/kernel/compare.ml#L371-L373)
### Typage de `check u for t` et de `delim`
<!-- src/kernel/typing.ml | (* the type of [u] says nothing about [t] if [u] loops or uses a continuation *) | Typ_Delm(p) -->
[`src/kernel/typing.ml`, lines 2489 to 2508](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L2489-L2508)
`u` doit être total. Relire aussi la condition de pureté de `delim`, absente de la thèse.

### `try_eval` dans le pool
<!-- src/kernel/equiv.ml | | Eval    -> | Erase.Erasure_error _ | Exit -> add_term po t) -->
[`src/kernel/equiv.ml`, lines 420 to 431](https://github.com/craff/pml/blob/latest/src/kernel/equiv.ml#L420-L431)
Un terme qui lit l'horloge n'est plus remplacé par sa valeur. À vérifier aussi : l'évaluation de `save`, et celle
d'un terme non typé.

## 2. Équivalence et unification

### Sous-termes retirés pour éviter l'occur-check
<!-- src/kernel/compare.ml | | (UVar(_,u1)    , _             ) when not strict || u1.uvar_key < 0 -> | if uvar_occurs u1 e2 then false else (uvar_set u1 e2; true) -->
[`src/kernel/compare.ml`, lines 224 to 237](https://github.com/craff/pml/blob/latest/src/kernel/compare.ml#L224-L237)
Quand ?u apparaît dans une condition du type, la condition est retirée, puis le test répond « égal ».
C'est correct pour une inclusion, dans un seul sens. Le même code sert pour une vraie égalité (arguments de types, témoins).

### β-réduction dans le pool
<!-- src/kernel/equiv.ml | | (Ptr.V_ptr pf, Ptr.V_ptr pv) -> | | (_           , _           ) -> raise Exit -->
[`src/kernel/equiv.ml`, lines 665 to 685](https://github.com/craff/pml/blob/latest/src/kernel/equiv.ml#L665-L685)
Thèse 3.3.16 : (λx.t) v ≡ t[x:=v] demande que v ne soit pas □ (`get_bs`).
`Case` et `Proj` réduisent sans ce test. À vérifier : C[□] et {l = □} sont-ils bien des valeurs ordinaires dans ton modèle ?

## 3. Restriction de valeur et sous-typage local

### Quantificateurs avec témoins
<!-- src/kernel/typing.ml | (* Universal quantification on the right. *) | gen_subtype ctx a b -->
[`src/kernel/typing.ml`, lines 819 to 826](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L819-L826)
Thèse 6.2 et figure 6.5 : ∀ à droite, et ∃ à gauche juste après, demandent que t soit équivalent à une valeur, sinon règle (Gen).
`t_is_val` ignore si la valeur peut être □.

### Application forte
<!-- src/kernel/typing.ml | (* it we are not checking for a total application, we | if strong then Typ_Func_s(p1,p2) else Typ_Func_e(p1,p2) -->
[`src/kernel/typing.ml`, lines 2325 to 2342](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L2325-L2342)
Thèse, lemme 5.3.8 : l'argument doit être équivalent à une valeur. Ici, l'absence de `CallCC` suffit, même si l'argument peut boucler.
L'argument est évalué avant la fonction, donc cela me paraît correct. À confirmer, avec les flèches `lazy`.

### Résultat d'une fonction totale
<!-- src/kernel/typing.ml | let check_right () = | Contradiction -> None -->
[`src/kernel/typing.ml`, lines 1018 to 1028](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L1018-L1028)
Quand la flèche est totale, (t w) est supposé être une valeur pour prouver b1 ⊂ b2. Ce n'est pas dans la thèse, qui n'a pas d'effets dans les flèches.
La totalité est lue à cet instant (`know_sub`) : à vérifier si elle est encore une variable.

### Hypothèses tirées de la négation du but
<!-- src/kernel/typing.ml | let learn_neg_equivalences | | Func(t,b,_,_,_), Some arg -> (a, learn_equivalences ctx arg b) -->
[`src/kernel/typing.ml`, lines 543 to 557](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L543-L557)
Pour prouver v : c, on suppose les conditions sans lesquelles c serait vrai. C'est la lecture sémantique des opérateurs de choix (thèse 6.4).
Cas à relire : l'argument `arg` quand c = a ⇒ b.

### Buts retardés des restrictions
<!-- src/kernel/typing.ml | let prove_goals : ctxt -> rel list -> term -> prop -> ctxt = fun ctx cs t a -> | { ctx with goals = [] } -->
[`src/kernel/typing.ml`, lines 677 to 696](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L677-L696)
La règle « restriction à droite » demande la preuve de la condition. Ici elle est retardée jusqu'à la fin du sous-typage.
À vérifier : chaque règle qui change de sujet ou ajoute une hypothèse prouve d'abord ses buts. J'ai relu les cas un par un sans trouver d'oubli.

## 4. Ordinaux et preuves circulaires

### Ordre des ordinaux
<!-- src/kernel/ordinal.ml | let rec leq_i_ordi : positives -> ordi -> int -> ordi -> bool = | || (i > 0 && eq_expr ~strict:false (oadd o1 i) o2) -->
[`src/kernel/ordinal.ml`, lines 38 to 65](https://github.com/craff/pml/blob/latest/src/kernel/ordinal.ml#L38-L65)
TOPLAS, figure 1 et lemme 2.12. Le code admet ∞ < ∞ (`Conv` à droite), et un témoin est inférieur strict seulement si sa borne est positive.
À vérifier : `eq_expr ~strict:false` peut instancier une variable d'ordinal pendant le test.

### Taille donnée à μ∞ à gauche
<!-- src/kernel/typing.ml | (* A size is needed to reason by induction. *) | Sub_FixM_l(false, subtype ctx t (none (FixM(s,o',f,l))) b) -->
[`src/kernel/typing.ml`, lines 875 to 881](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L875-L881)
De t ∈ μ_∞ F, on tire t ∈ μ_o' F avec o' < ∞. Il faut que ∞ soit un ordinal limite. Cette règle n'est pas dans la figure 6.7.

### Dépliage à l'infini
<!-- src/kernel/typing.ml | (* Mu right and Nu Left, infinite case. *) | Sub_FixN_l(true, subtype ctx t (unroll_FixN s o f l) b) -->
[`src/kernel/typing.ml`, lines 1142 to 1146](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L1142-L1146)
μ_∞ F contient F(μ_∞ F), sans condition de positivité sur F.
Je le crois vrai si μ_o est défini par une union croissante et si ∞ est assez grand. C'est à écrire quelque part.

### Généralisation des ordinaux d'un point fixe
<!-- src/kernel/misc.ml | let rec bind_all : type p. occ -> p ex loc -> p ebox = fun o e -> | map ~mapper:{mapper} e -->
[`src/kernel/misc.ml`, lines 326 to 353](https://github.com/craff/pml/blob/latest/src/kernel/misc.ml#L326-L353)
TOPLAS, règles G et G⁺. Les ∞ en position négative pour μ, positive pour ν, deviennent des paramètres.
L'instance de départ est exacte, donc la correction ne dépend pas de la polarité, à ce qu'il me semble.

### Relations entre les ordinaux d'un schéma
<!-- src/kernel/typing.ml | and get_relat  : ordi array -> (int * int) list = | !l -->
[`src/kernel/typing.ml`, lines 1674 to 1691](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L1674-L1691)
Donne les o_i < o_j supposés dans la preuve du schéma ; ils ne sont pas revérifiés au premier usage.
Le cas `Succ` donnerait la relation à l'envers (o+1 < o). Je crois qu'il n'arrive jamais : à supprimer ou à justifier.

### Usage d'une hypothèse d'induction
<!-- src/kernel/typing.ml | (* Check positivity of ordinals. *) | Sub_Ind(ih) -->
[`src/kernel/typing.ml`, lines 1451 to 1463](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L1451-L1463)
TOPLAS, définitions 4.4 et 4.6 : positivité et ordre des ordinaux de l'instance, puis arête du graphe d'appels.
À vérifier : les variables d'ordinal encore libres ici, qui sont choisies plus tard par `build_matrix`.

## 5. Effets et totalité (hors thèse)

### Quand la terminaison n'est pas vérifiée
<!-- src/kernel/typing.ml | and has_loop : prop -> bool = | in fn c -->
[`src/kernel/typing.ml`, lines 1599 to 1612](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L1599-L1612)
Si une flèche du résultat a l'effet `Loop`, aucun appel récursif fait sous `Loop` n'entre dans le graphe.
Mes essais avec une flèche totale devant une flèche `⇏` ont été refusés, comme il faut.

### Preuve de sous-typage donnée par l'utilisateur
<!-- src/kernel/typing.ml | | Univ(V,f) -> | ([],[],[],v,a1,a2) -->
[`src/kernel/typing.ml`, lines 1563 to 1576](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L1563-L1576)
L'effet `eff` de la flèche n'est pas regardé : une « preuve » qui boucle suffirait.
Je n'ai pas pu l'atteindre, car seule la notation `⊂`, qui est totale, est acceptée. Un test `Effect.know_sub eff []` coûterait une ligne.

## 6. Axiomes

### Axiome du choix par l'horloge
<!-- src/kernel/ast.ml | let ac_right a v = | (equiv psi_n true (valu no_pos (box v))))) -->
[`src/kernel/ast.ml`, lines 772 to 777](https://github.com/craff/pml/blob/latest/src/kernel/ast.ml#L772-L777)
`χ v` donne n avec ψ⟨n⟩ ≡ v. C'est l'instruction « quote » de Krivine : il faut que les valeurs soient dénombrables modulo ≡.
À l'exécution, deux appels donnent deux nombres. Le pool ne les identifie pas.

### Mot-clé `axiom`
<!-- src/kernel/typing.ml | | Hint({elt = Axiom; _},u) -> | let (_,_,r) = type_term ctx u (strip c) in r -->
[`src/kernel/typing.ml`, lines 2540 to 2546](https://github.com/craff/pml/blob/latest/src/kernel/typing.ml#L2540-L2546)
Admet toute équation du type, y compris une hypothèse d'appartenance t∈a, qui n'est pas qu'une équation.
Question : l’utilisateur peut-il savoir qu’un théorème dépend d’un axiome ? Je n’ai pas cherché.

### Lois des tableaux
<!-- lib/array.pml | val part_bounds : ∀i a, ∀t∈part⟨i,a⟩, ∀x y:τ, | (∀k∈index⟨i,t⟩, array_get t k ≡ array_get u k) ⇒ t ≡ u = fun t u h1 h2 h { axiom } -->
[`lib/array.pml`, lines 54 to 65](https://github.com/craff/pml/blob/latest/lib/array.pml#L54-L65)
Axiomes du calcul des bornes et de l'extensionalité. L'extensionalité donne t ≡ u : aucune opération ne doit distinguer deux tableaux égaux, y compris `array_new`.
À vérifier aussi : les tableaux vides, dont les bornes ne sont pas uniques.
