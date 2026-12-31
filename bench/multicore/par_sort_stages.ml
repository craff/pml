(* The versions of bench/par_sort_stages.pml: the merges are also parallel, piece by piece. *)
let[@tail_mod_cons] rec merge (l1 : int list) l2 = match l1 with
  | [] -> l2
  | x1::r1 ->
     match l2 with
     | [] -> l1
     | x2::r2 -> if x1 <= x2 then x1 :: merge r1 l2 else x2 :: merge l1 r2
let rec split l left right = match l with
  | [] -> (left, right)
  | x::l -> split l (x::right) left
let rec msort k l = if k = 0 then l else
  let (left, right) = split l [] [] in
  merge (msort (k-1) left) (msort (k-1) right)
(* A sorted list in pieces. The next ones are computed in parallel. *)
type pieces = End | Piece of int list * next
and next = (unit -> unit) * pieces option ref

(* Merge two lists that start with [l1] and [l2]. The first piece starts with the reverse of [acc] and it has
   [n+1] more elements, or it is the end of one of the lists. *)
let rec merge_pieces n l1 next1 l2 next2 acc = match l1 with
  | [] -> (match Pool.join_only next1 with
     | End -> Piece (List.rev_append acc l2, next2)
     | Piece (l1, next1) -> merge_pieces n l1 next1 l2 next2 acc)
  | x1::r1 -> match l2 with
     | [] -> (match Pool.join_only next2 with
        | End -> Piece (List.rev_append acc l1, next1)
        | Piece (l2, next2) -> merge_pieces n l1 next1 l2 next2 acc)
     | x2::r2 ->
        let (x, l1, l2) = if x1 <= x2 then (x1, r1, l2) else (x2, l1, r2) in
        if n > 0 then merge_pieces (n-1) l1 next1 l2 next2 (x::acc)
        else Piece (List.rev (x::acc),
                    Pool.fork_task (fun () -> merge_pieces 4095 l1 next1 l2 next2 []))

let rec par_sort d k l : next = Pool.fork_task (fun () ->
  if d = 0 || k = 0 then Piece (msort k l, Pool.fork_task (fun () -> End)) else
  let (left, right) = split l [] [] in
  let left = par_sort (d-1) (k-1) left in
  merge_pieces 4095 [] left [] (par_sort (d-1) (k-1) right) [])

let rec gen k (x, l) =
  if k = 0 then ((x * 1103515245 + 12345) mod 2147483648, x :: l)
  else gen (k-1) (gen (k-1) (x, l))
let rec hash l acc = match l with
  | [] -> acc
  | x::l -> hash l ((acc * 31 + x) mod 1099511627776)
let rec hash_pieces p acc = match p with
  | End -> acc
  | Piece (l, next) -> hash_pieces (Pool.join_only next) (hash l acc)
let rec print_digits n =
  if n <> 0 then (print_digits (n / 2); print_string (if n mod 2 = 0 then "0" else "1"))
let rec loop n l acc = if n = 0 then acc else loop (n-1) l (hash_pieces (Pool.join_only (par_sort 6 20 l)) acc)
let _ = Pool.run (fun () ->
  print_digits (loop 3 (snd (gen 20 (1, []))) 0); print_newline ())
