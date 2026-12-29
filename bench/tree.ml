type nat = Z | S of nat
let rec of_int n = if n = 0 then Z else S (of_int (n-1))
let rec add n m = match n with Z -> m | S p -> S (add p m)
type either = InL of nat | InR of nat
let rec sub_aux n m = match n with
  | Z -> InL Z
  | S n' ->
     match m with
     | Z -> InR n'
     | S m' -> match sub_aux n' m' with InL r -> InL (S r) | InR d -> InR d
let sub_size n m = match m with S m' -> sub_aux n m' | Z -> assert false
let rec modulo n m = match sub_size n m with
  | InL r -> r
  | InR n' -> match n' with Z -> Z | S _ -> modulo n' m
let rec print n = match n with Z -> print_string "0" | S p -> print_string "S"; print p
let not b = if b then false else true
let xor a b = if a then not b else b
type 'a tree23 =
  | E
  | N2 of { l : 'a tree23; x : 'a; r : 'a tree23 }
  | N3 of { l : 'a tree23; x : 'a; m : 'a tree23; y : 'a; r : 'a tree23 }
type cmp = Le | Eq | Ge
type 'a add23 = T of 'a tree23 | P of { l : 'a tree23; x : 'a; r : 'a tree23 }
let rec add_aux f x t = match t with
  | E    -> P { l = E; x; r = E }
  | N2 c ->
     (match f x c.x with
      | Le -> (match add_aux f x c.l with
               | T t -> T (N2 { l = t; x = c.x; r = c.r })
               | P n -> T (N3 { l = n.l; x = n.x; m = n.r; y = c.x; r = c.r }))
      | Eq -> T t
      | Ge -> (match add_aux f x c.r with
               | T t -> T (N2 { l = c.l; x = c.x; r = t })
               | P n -> T (N3 { l = c.l; x = c.x; m = n.l; y = n.x; r = n.r })))
  | N3 c ->
     match f x c.x with
     | Le -> (match add_aux f x c.l with
              | T t -> T (N3 { l = t; x = c.x; m = c.m; y = c.y; r = c.r })
              | P n -> P { l = N2 { l = n.l; x = n.x; r = n.r }; x = c.x
                         ; r = N2 { l = c.m; x = c.y; r = c.r } })
     | Eq -> T t
     | Ge ->
        match f x c.y with
        | Le -> (match add_aux f x c.m with
                 | T t -> T (N3 { l = c.l; x = c.x; m = t; y = c.y; r = c.r })
                 | P n -> P { l = N2 { l = c.l; x = c.x; r = n.l }; x = n.x
                            ; r = N2 { l = n.r; x = c.y; r = c.r } })
        | Eq -> T t
        | Ge -> (match add_aux f x c.r with
                 | T t -> T (N3 { l = c.l; x = c.x; m = c.m; y = c.y; r = t })
                 | P n -> P { l = N2 { l = c.l; x = c.x; r = c.m }; x = c.y
                            ; r = N2 { l = n.l; x = n.x; r = n.r } })
let add_tree f x t = match add_aux f x t with
  | T u -> u
  | P c -> N2 { l = c.l; x = c.x; r = c.r }
let rec cmp_key k l = match k with
  | []    -> Eq
  | b::k' ->
     match l with
     | []    -> Eq
     | c::l' ->
        if b then (if c then cmp_key k' l' else Ge)
        else (if c then Le else cmp_key k' l')
let rec bit n k = match k with
  | [] -> false | b::k -> match n with Z -> b | S n -> bit n k
let rec snoc k b = match k with [] -> [b] | c::k -> c :: snoc k b
let n2 = of_int 2 and n4 = of_int 4 and n9 = of_int 9
let next k = match k with
  | []   -> []
  | b::l -> snoc l (xor b (xor (bit n2 l) (xor (bit n4 l) (bit n9 l))))
let rec pow2 n f x = match n with Z -> f x | S p -> pow2 p f (pow2 p f x)
type state = { key : bool list; tree : bool list tree23 }
let step s = { key = next s.key; tree = add_tree cmp_key s.key s.tree }
let rec start n = match n with Z -> [] | S n -> true :: start n
let rec size t = match t with
  | E    -> Z
  | N2 c -> S (add (size c.l) (size c.r))
  | N3 c -> S (S (add (size c.l) (add (size c.m) (size c.r))))
let _ =
  let s = pow2 (of_int 20) step { key = start (of_int 14); tree = E } in
  print (modulo (size s.tree) (of_int 7)); print_newline ()
