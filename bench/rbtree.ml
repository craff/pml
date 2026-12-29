type color = Red | Black
type tree = Leaf | Node of { c : color; l : tree; k : int; v : bool; r : tree }
let node c l k v r = Node { c; l; k; v; r }
let balance_left l k v r = match l with
  | Node { c = Red; l = Node { c = Red; l = a; k = kx; v = vx; r = b }; k = ky; v = vy; r = c }
  | Node { c = Red; l = a; k = kx; v = vx; r = Node { c = Red; l = b; k = ky; v = vy; r = c } } ->
     node Red (node Black a kx vx b) ky vy (node Black c k v r)
  | _ -> node Black l k v r
let balance_right l k v r = match r with
  | Node { c = Red; l = Node { c = Red; l = b; k = ky; v = vy; r = c }; k = kz; v = vz; r = d }
  | Node { c = Red; l = b; k = ky; v = vy; r = Node { c = Red; l = c; k = kz; v = vz; r = d } } ->
     node Red (node Black l k v b) ky vy (node Black c kz vz d)
  | _ -> node Black l k v r
let rec ins t (k : int) v = match t with
  | Leaf -> node Red Leaf k v Leaf
  | Node ({ c = Red; _ } as n) ->
     if k < n.k then node Red (ins n.l k v) n.k n.v n.r
     else if n.k < k then node Red n.l n.k n.v (ins n.r k v) else node Red n.l k v n.r
  | Node n ->
     if k < n.k then balance_left (ins n.l k v) n.k n.v n.r
     else if n.k < k then balance_right n.l n.k n.v (ins n.r k v) else node Black n.l k v n.r
let insert t k v = match ins t k v with
  | Leaf   -> Leaf
  | Node n -> node Black n.l n.k n.v n.r
let rec repeat n x t =
  if n = 0 then t else
    repeat (n-1) ((x * 1103515245 + 12345) mod 2147483648) (insert t (x / 1024) (x mod 10 = 0))
let rec count t acc = match t with
  | Leaf   -> acc
  | Node n -> count n.r (count n.l (if n.v then acc + 1 else acc))
let rec print_digits n = if n > 0 then (print_digits (n / 2); print_int (n mod 2))
let _ = print_digits (count (repeat 1048576 1 Leaf) 0); print_newline ()
