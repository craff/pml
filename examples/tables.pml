// The divisors of the numbers from 1 to 60: a tree of these numbers, and a table that is sorted by a click on a title.
include lib.bool
include lib.option
include lib.comparison
include lib.nat
include lib.order
include lib.list
include lib.list_insert_sort
include lib.uint64
include lib.uint64_proofs
include lib.uint64_total
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.drawing
include lib.control
include lib.scroll
include lib.split
include lib.rows
include lib.tree
include lib.grid
include lib.app

//// Numbers /////////////////////////////////////////////////////////////////

type facts = { number : uint64 ; count : uint64 ; sum : uint64 }
// The [k] numbers from [d] that divide [n], and the [k] numbers from [n].
val rec facts_from : uint64 ⇒ uint64 ⇒ nat ⇒ facts = fun n d k {
  case k { 0 → { number = n, count = 0u64, sum = 0u64 } | S[k] →
    let f = facts_from n (d + 1u64) k;
    if 0u64 < d { if n % d =? 0u64 { { number = n, count = f.count + 1u64, sum = f.sum + d } } else { f } } else { f } } }
val rec numbers_from : uint64 ⇒ nat ⇒ list⟨facts⟩ = fun n k { case k { 0 → [] | S[p] → facts_from n 1u64 60 :: numbers_from (n + 1u64) p } }
val numbers : list⟨facts⟩ = numbers_from 1u64 60

val fact : uint64 ⇒ facts ⇒ uint64 = fun column f { if column =? 0u64 { f.number } else { if column =? 1u64 { f.count } else { f.sum } } }
val order_of : sorted_by ⇒ total_preorder⟨facts⟩ = fun o {
  let r : total_preorder⟨facts⟩ = order_by (fact o.column) by_value; if o.down { opposite r } else { r } }

// The numbers that have [d] divisors, and the groups from [d].
val rec with_count : uint64 ⇒ list⟨facts⟩ ⇒ tree = fun d l {
  case l { [] → End | f :: l → let x = with_count d l; if f.count =? d { Line[{ text = decimal f.number, opened = false, inside = End, next = x }] } else { x } } }
val rec groups : uint64 ⇒ nat ⇒ tree = fun d k {
  case k { 0 → End | S[k] →
    let next = groups (d + 1u64) k; let x = with_count d numbers;
    if is_empty x { next } else { Line[{ text = concat (decimal d :: (if d =? 1u64 { " divisor" } else { " divisors" }) :: []), opened = d =? 2u64, inside = x, next = next }] } } }

//// The program /////////////////////////////////////////////////////////////

// [chosen] is a number, or 0.
type document = { tree : tree ; path : path ; chosen : uint64 ; order : sorted_by ; rows : list⟨facts⟩ }
type action = [ Tree of tree_click ; Row of uint64 ; Sort of uint64 ]
val rec number_named : str ⇒ list⟨facts⟩ ⇒ uint64 = fun s l {
  case l { [] → 0u64 | f :: l → case str_compare s (decimal f.number) { Eq → f.number | Ls → number_named s l | Gr → number_named s l } } }
val rec nth_number : list⟨facts⟩ ⇒ uint64 ⇒ uint64 = fun l i { case l { [] → 0u64 | f :: l → if i =? 0u64 { f.number } else { nth_number l (i - 1u64) } } }
val rec row_of_number : list⟨facts⟩ ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun l n i {
  case l { [] → i | f :: l → if f.number =? n { i } else { row_of_number l n (i + 1u64) } } }
val act : action ⇒ document ⇒ document = fun a d {
  case a {
    Tree[c] → case c {
      Toggle[p] → { tree = toggle p d.tree, path = d.path, chosen = d.chosen, order = d.order, rows = d.rows }
      Choose[p] → let n = case text_at p d.tree { None → 0u64 | Some[s] → number_named s numbers };
        { tree = d.tree, path = p, chosen = n, order = d.order, rows = d.rows } }
    Row[i]  → { tree = d.tree, path = d.path, chosen = nth_number d.rows i, order = d.order, rows = d.rows }
    // a second click on the same title gives the opposite order
    Sort[i] → let o : sorted_by = { column = i, down = i =? d.order.column && not d.order.down };
      { tree = d.tree, path = d.path, chosen = d.chosen, order = o, rows = isort (order_of o) d.rows } } }

val titles : list⟨title⟩ =
  { text = "Number", width = 100u64, is_number = true } :: { text = "Divisors", width = 100u64, is_number = true }
  :: { text = "Their sum", width = 120u64, is_number = true } :: []
val texts : facts ⇒ list⟨str⟩ = fun f { decimal f.number :: decimal f.count :: decimal f.sum :: [] }
val in_tree : tree_click ⇒ action = fun c { Tree[c] }
val in_row : uint64 ⇒ action = fun i { Row[i] }
val sort_by : uint64 ⇒ action = fun i { Sort[i] }
val program : app⟨document,action⟩ =
  { start = { tree = groups 1u64 12, path = Here, chosen = 0u64, order = { column = 0u64, down = false }, rows = numbers }
  , step = act, ending = when_closed, clock = no_clock, effects = no_effects
  , view = fun d {
      margin 10u64 (split_beside (scrolled_rows 300u64 (tree_view d.tree d.path in_tree))
        (grid titles (map texts d.rows) (row_of_number d.rows d.chosen 0u64) d.order 300u64 in_row sort_by)) } }
val main : {} =
  try fail { run_app program "Tables" 560u64 400u64 fail } with e { print_str (error_name e); print "\n" }
