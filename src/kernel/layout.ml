(** Representation of records and constructors, computed from the live nodes of
    the flow graph. A label [l] has an index [i(l)] and a record [r] has a size
    [s(r)]. The field [l] of [r] is at position [i(l) mod s(r)]. A constructor
    only has an index. Dead fields have no position.

    TODO: PML1 also had a factor [o(r)] in some records. With a position like
    [((i(l) * o(r)) mod p) mod s(r)] for a fixed prime [p], records with different
    factors have independent constraints. Without [p], the factor is useless. To
    try with examples of objects that use a lot of inheritance. *)

module M = Map.Make(String)

type t =
  { labels  : int M.t                 (** index of the labels *)
  ; sizes   : (Flow.t, int) Hashtbl.t (** size of the records *)
  ; projs   : (Flow.t, int option) Hashtbl.t
  (** position read by the projections, if it is the same for all the records *)
  ; constrs : int M.t                 (** index of the constructors *) }

(** A set of names that must have distinct positions. *)
type set =
  { names  : string list
  ; weight : int         (** number of nodes with this set *)
  ; mutable modulo : int (** 0 for the index itself *)
  ; mutable fails  : int }

let pos s i = if s.modulo = 0 then i else i mod s.modulo

let rec gcd a b = if b = 0 then a else gcd b (a mod b)

(** Search the smallest indexes, first [max_steps] choices only. The index of a name is less
    than the bound of the sets that contain it. *)
let max_steps = 20_000

let search : (set list -> int) -> set list -> string list -> int M.t option =
  fun bound sets names ->
  let steps = ref 0 in
  (* the positions already used in each set *)
  let places = List.map (fun s -> (s, Bytes.make (if s.modulo = 0 then bound [s] else s.modulo) '\000')) sets in
  let around = List.map (fun n ->
    let sets = List.filter (fun (s,_) -> List.mem n s.names) places in
    (n, sets, bound (List.map fst sets))) names in
  let rec fn idx l = match l with
    | []           -> Some idx
    | (n, sets, bound)::l ->
       let put c i = List.iter (fun (s,u) -> Bytes.set u (pos s i) c) sets in
       let rec gn i =
         if i >= bound || !steps > max_steps then None else
         match List.find_opt (fun (s,u) -> Bytes.get u (pos s i) <> '\000') sets with
         | Some(s,_) -> s.fails <- s.fails + 1; gn (i+1)
         | None      ->
            incr steps; put '\001' i;
            match fn (M.add n i idx) l with
            | None -> put '\000' i; gn (i+1)
            | res  -> res
       in
       gn 0
  in
  fn M.empty around

(** Split into independent problems, the most constrained names first. *)
let split : set list -> (set list * string list) list = fun sets ->
  let add acc s =
    let test (_, ns) = List.exists (fun n -> List.mem n ns) s.names in
    let (near, far) = List.partition test acc in
    (s :: List.concat_map fst near,
     List.sort_uniq compare (s.names @ List.concat_map snd near)) :: far
  in
  let fn (sets, names) =
    let degree n =
      let gn d s = if List.mem n s.names then d + List.length s.names else d in
      List.fold_left gn 0 sets
    in
    (sets, List.stable_sort (fun n m -> compare (degree m) (degree n)) names)
  in
  List.map fn (List.fold_left add [] sets)

(** Records: the sizes are the number of live fields, if this is possible. *)
let solve_modulo : set list * string list -> int M.t = fun (sets, names) ->
  let nb = List.length names in
  let try_sizes () =
    List.iter (fun s -> s.fails <- 0) sets;
    (* after the least common multiple, the positions are the same again *)
    let lcm n s = min 5000 (n / gcd n s.modulo * s.modulo) in
    search (List.fold_left lcm 1) sets names
  in
  (* there is a solution when all the sizes are [nb] *)
  let rec grow () = match try_sizes () with
    | Some idx -> idx
    | None     ->
       let cost s = float s.fails /. float s.weight in
       let sets = List.filter (fun s -> s.modulo < nb) sets in
       let sets = List.sort (fun s t -> compare (cost t) (cost s)) sets in
       (List.hd sets).modulo <- (List.hd sets).modulo + 1;
       grow ()
  in
  let shrink idx s =
    if s.modulo = List.length s.names then idx else
      begin
        s.modulo <- s.modulo - 1;
        match try_sizes () with
        | Some idx -> idx
        | None     -> s.modulo <- s.modulo + 1; idx
      end
  in
  List.fold_left shrink (grow ()) sets

(** Constructors: the greatest index is as small as possible. *)
let solve_index : set list * string list -> int M.t = fun (sets, names) ->
  let rec fn bound = match search (fun _ -> bound) sets names with
    | Some idx -> idx
    | None     -> fn (bound + 1)
  in
  fn (List.fold_left (fun n s -> max n (List.length s.names)) 1 sets)

let solve f sets =
  List.fold_left (fun idx p -> M.union (fun _ i _ -> Some i) idx (f p))
    M.empty (split sets)

(** Nodes with the same set of names share the same constraint. *)
let sets : int -> (Flow.t, string list) Hashtbl.t -> set list * (Flow.t -> set) =
  fun m tbl ->
  let nodes = Hashtbl.create 101 in
  Hashtbl.iter (fun k ns ->
    let ns = List.sort_uniq compare ns in
    let n = try Hashtbl.find nodes ns with Not_found -> 0 in
    Hashtbl.replace nodes ns (n+1)) tbl;
  let res = Hashtbl.create 101 in
  Hashtbl.iter (fun names weight ->
    let modulo = m * List.length names in
    Hashtbl.add res names { names; weight; modulo; fails = 0 }) nodes;
  let find k = Hashtbl.find res (List.sort_uniq compare (Hashtbl.find tbl k)) in
  let all = List.of_seq (Hashtbl.to_seq_values res) in
  (List.sort (fun s t -> compare s.names t.names) all, find)

(** Position of a field in a record. *)
let field : t -> Flow.t -> string -> int = fun t k l ->
  M.find l t.labels mod Hashtbl.find t.sizes k

(** [compute links] where [links] contains the links between live nodes. *)
let compute : (Flow.t * Flow.t) list -> t = fun links ->
  let fields = Hashtbl.create 101 in
  let cases  = Hashtbl.create 101 in
  let add tbl k n =
    let ns = try Hashtbl.find tbl k with Not_found -> [] in
    if not (List.mem n ns) then Hashtbl.replace tbl k (n::ns)
  in
  let fn (f, u) = match (f, u) with
    | (Flow.Rec _    , Flow.Prj(_,l)) -> add fields f l
    | (Flow.Con(_,c) , Flow.Cas _   ) -> add cases u c
    | _                               -> ()
  in
  List.iter fn links;
  let (fs, find) = sets 1 fields in
  let (cs, _   ) = sets 0 cases in
  let labels = solve solve_modulo fs in
  let sizes = Hashtbl.create 101 in
  Hashtbl.iter (fun k _ -> Hashtbl.add sizes k (find k).modulo) fields;
  let projs = Hashtbl.create 101 in
  let t = { labels; sizes; projs; constrs = solve solve_index cs } in
  let fn (f, u) = match (f, u) with
    | (Flow.Rec _, Flow.Prj(_,l)) ->
       let p = Some (field t f l) in
       let q = try Hashtbl.find projs u with Not_found -> p in
       Hashtbl.replace projs u (if p = q then p else None)
    | _                           -> ()
  in
  List.iter fn links; t

(** Test that names used together, during the evaluation, are not confused. *)
let check : t -> (Flow.t * Flow.t) list -> unit = fun t uses ->
  let seen = Hashtbl.create 101 in
  let test k n i =
    match Hashtbl.find_opt seen (k,i) with
    | None               -> Hashtbl.add seen (k,i) n
    | Some m when m = n  -> ()
    | Some m             ->
       Output.wrn_msg "flow: %a confuses %s and %s" Flow.print k m n
  in
  let fn (f, u) = match (f, u) with
    | (Flow.Rec _    , Flow.Prj(_,l)) -> test f l (field t f l)
    | (Flow.Con(_,c) , Flow.Cas _   ) -> test u c (M.find c t.constrs)
    | _                               -> ()
  in
  (* a use which is not in the graph is reported by [Flow.check_uses] *)
  List.iter (fun u -> try fn u with Not_found -> ()) uses

let log : t -> unit = fun t ->
  let open Flow in
  M.iter (log_flw "label %s: %d") t.labels;
  M.iter (log_flw "constructor %s: %d") t.constrs;
  let fn k n = log_flw "%a: size %d" print k n in
  Hashtbl.iter fn t.sizes;
  let fn k p = match p with
    | None   -> log_flw "%a: the position depends on the size" print k
    | Some p -> log_flw "%a: position %d" print k p
  in
  Hashtbl.iter fn t.projs
