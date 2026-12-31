(** Patterns inside patterns, translated to [case] before typing. *)

open Pos
open Raw

type pattern =
  | Var    of strloc * raw_ex option          (** [_] is a name too *)
  | Cons   of strloc * pattern option
  | Record of (strloc * pattern) list         (** tuples also *)
  | Number of (Prim.kind * int64) loc         (** a machine integer *)

exception Mixed_patterns of strloc   (** a constructor, where another line has a record *)
exception Missing_numbers of pos     (** no line for the other numbers *)
exception Unused_pattern of pos      (** this line is never chosen *)

(** Without a pattern inside: [Raw.pattern_matching] is enough. *)
let is_simple p =
  let is_var p = match p with Var _ -> true | _ -> false in
  match p with
  | Cons(_, (None | Some (Var _))) -> true
  | Cons(_, Some (Record fs))      -> List.for_all (fun (_,p) -> is_var p) fs
  | _                              -> false

let rec position p = match p with
  | Var(x,_)          -> x.pos
  | Cons(c,_)         -> c.pos
  | Record((_,p)::_)  -> position p
  | Record []         -> no_pos
  | Number n          -> n.pos

let mixed p = raise (Mixed_patterns (in_pos (position p) (match p with Cons(c,_) -> c.elt | _ -> "number")))

(** A line: the patterns which remain for each column, the variables which are already known, and
    the term. *)
type line = { patterns : pattern list; vars : (strloc * raw_ex option * raw_ex) list; term : raw_ex
            ; used : bool ref }

(** [case values { lines }]. The columns are read from the left to the right, and the first line that
    accepts the values is chosen. [complete] gives all the constructors of a type from some of them, for
    the other cases: typing says if one is missing. The term of a line is copied if several branches
    choose it. *)
let translate _loc : (string list -> string list) -> raw_ex list -> (pattern list * raw_ex) list -> raw_ex = fun complete values lines ->
  let count = ref 0 in
  let new_var pos = incr count; in_pos pos (Printf.sprintf "$p%d" !count) in
  let any = Var(none "_", None) in
  (* the column number [i] replaced by [l] *)
  let replace i l' l = List.concat (List.mapi (fun j x -> if i = j then l' else [x]) l) in
  let bind v p line = match p with
    | Var({elt = "_"; _}, None) -> line
    | Var(x,a)                  -> { line with vars = (x,a,v) :: line.vars }
    | _                         -> assert false
  in
  let rec lines_to values lines = match lines with
    | []           -> None
    | first::_     ->
       let rec column i = function
         | []       -> None
         | Var _::l -> column (i+1) l
         | _        -> Some i
       in
       match column 0 first.patterns with
       | None   ->
          let first = List.fold_left2 (fun l v p -> bind v p l) first values first.patterns in
          first.used := true;
          let fn t (x,a,v) = let_binding x.pos `Non (`LetArgVar(x,a)) v t in
          Some (List.fold_left fn first.term first.vars)
       | Some i ->
          let v = List.nth values i in
          let get line = List.nth line.patterns i in
          match get first with
          | Var _     -> assert false
          | Record _  ->
             let add ls (l,_) = if List.exists (fun m -> m.elt = l.elt) ls then ls else ls @ [l] in
             let labels ls line = match get line with
               | Record fs -> List.fold_left add ls fs
               | _         -> ls
             in
             let labels = List.fold_left labels [] lines in
             let fields line = match get line with
               | Record fs -> ([line], List.map (fun l ->
                   match List.find_opt (fun (m,_) -> m.elt = l.elt) fs with
                   | Some (_,p) -> p
                   | None       -> any) labels)
               | Var _ as p -> ([bind v p line], List.map (fun _ -> any) labels)
               | Cons _ | Number _ as p -> mixed p
             in
             let line l = match fields l with
               | ([l], ps) -> { l with patterns = replace i ps l.patterns }
               | _         -> assert false
             in
             (* the flow of the values needs the position of each projection, and of each case *)
             let project l =
               let field line = match get line with
                 | Record fs -> Option.map snd (List.find_opt (fun (m,_) -> m.elt = l.elt) fs)
                 | _         -> None in
               in_pos (position (List.hd (List.filter_map field lines))) (EProj(v, ref `T, l)) in
             lines_to (replace i (List.map project labels) values) (List.map line lines)
          | Number n   ->
             let is_not l = match get l with Number m -> m.elt <> n.elt | _ -> true in
             let line l = match get l with
               | Number m when m.elt = n.elt -> Some { l with patterns = replace i [] l.patterns }
               | Number _                    -> None
               | Var _ as p                  -> let l = bind v p l in Some { l with patterns = replace i [] l.patterns }
               | p                           -> mixed p
             in
             let (k,_) = n.elt in
             let app t u = in_pos n.pos (EAppl(t, u, NoLz)) in
             let test = app (app (in_pos n.pos (EOper(Prim.op_name k Prim.Eq))) v)
                          (in_pos n.pos (ENumb(fst n.elt, snd n.elt))) in
             (match (lines_to (replace i [] values) (List.filter_map line lines), lines_to values (List.filter is_not lines)) with
              | (Some t, Some u) -> Some (if_then_else n.pos test t u)
              | _                -> raise (Missing_numbers n.pos))
          | Cons(c0,_) ->
             let add cs line = match get line with
               | Cons(c,_) when not (List.exists (fun d -> d.elt = c.elt) cs) -> cs @ [c]
               | _                                                           -> cs
             in
             let branch c =
               let args = List.filter_map (fun l ->
                 match get l with Cons(d,p) when d.elt = c.elt -> Some p | _ -> None) lines in
               let has_arg = List.exists (fun p -> p <> None) args in
               (* the name of the user, if all the lines of this branch give the same one *)
               let name l = match get l with
                 | Cons(_, Some (Var(x,None))) when x.elt <> "_" -> Some x.elt
                 | _                                             -> None in
               let reaches l = match get l with Cons(d,_) -> d.elt = c.elt | _ -> true in
               let x = match args with
                 | Some (Var(x,_))::_ when List.for_all (fun l -> name l = Some x.elt)
                                             (List.filter reaches lines) -> x
                 | _                                                     -> new_var c.pos in
               let line l = match get l with
                 | Cons(d,p) when d.elt = c.elt ->
                    let p = if name l = Some x.elt then any else Option.value p ~default:any in
                    Some { l with patterns = replace i (if has_arg then [p] else []) l.patterns }
                 | Var _ as p                   ->
                    let l = bind v p l in
                    Some { l with patterns = replace i (if has_arg then [any] else []) l.patterns }
                 | Cons _                       -> None
                 | Record _                     -> raise (Mixed_patterns c)
                 | Number _ as p                -> mixed p
               in
               let values = replace i (if has_arg then [evari None x] else []) values in
               let arg = if has_arg then Some (x, None) else None in
               Option.map (fun t -> ((c, arg), t)) (lines_to values (List.filter_map line lines))
             in
             let cs = List.fold_left add [] lines in
             let is_var line = match get line with Var _ -> true | _ -> false in
             let others = if not (List.exists is_var lines) then [] else
               List.filter (fun c -> not (List.exists (fun d -> d.elt = c) cs))
                 (complete (List.map (fun c -> c.elt) cs)) in
             let cs = cs @ List.map none others in
             Some (in_pos c0.pos (ECase(v, ref `T, List.filter_map branch cs)))
  in
  (* no need to build the tuple of [case (a, b) { … }] *)
  let (values, lines) = match values with
    | [{elt = EReco fs; _}] when fs <> [] && List.for_all (function ([Record _], _) -> true | _ -> false) lines ->
       let fields = function
         | [Record l] -> List.map (fun (c,_,_) ->
             match List.find_opt (fun (d,_) -> c.elt = d.elt) l with Some (_,p) -> p | None -> any) fs
         | l          -> l in
       (List.map (fun (_,v,_) -> v) fs, List.map (fun (l,t) -> (fields l, t)) lines)
    | _ -> (values, lines)
  in
  (* a value has a new name if it is not a variable, or if a pattern has a variable with this name *)
  let rec has x p = match p with
    | Var(y,_)         -> y.elt = x
    | Number _         -> false
    | Cons(_,p)        -> (match p with Some p -> has x p | None -> false)
    | Record fs        -> List.exists (fun (_,p) -> has x p) fs in
  let is_free v = match v.elt with
    | EVari(x,_) -> not (List.exists (fun (ps,_) -> List.exists (has x.elt) ps) lines)
    | _          -> false in
  let values = List.map (fun v -> if is_free v then (v, None) else
    let x = new_var v.pos in (evari None x, Some (x, v))) values in
  let names = List.filter_map snd values in
  let lines = List.map (fun (patterns, term) -> { patterns; vars = []; term; used = ref false }) lines in
  let t = match lines_to (List.map fst values) lines with
    | Some t -> t
    | None   -> in_pos _loc (ECase(fst (List.hd values), ref `T, [])) in
  List.iter (fun l -> if not !(l.used) then raise (Unused_pattern l.term.pos)) lines;
  List.fold_right (fun (x,v) t -> let_binding _loc `Non (`LetArgVar(x,None)) v t) names t
