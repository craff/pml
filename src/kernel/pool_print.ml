(** Printing of the pool, for the logs. *)

open Extra
open Bindlib
open Ptr
open Sorts
open Ast
open Pos
open Output
open Pool

let log_gph = Log.register 'g' (Some "gph")
                "raw graph instead of terms when printing the known equalities"
let log_gph = Log.(log_gph.p)

(** Printing closure. *)
let pcl : type a. Format.formatter -> a closure -> unit =
  fun ch (funptr,vs,ts) ->
    let prnt = Format.fprintf in
    let pex = Print.ex in
    let (vvars,b) = unmbind funptr in
    let (tvars,t) = unmbind b in
    let vvars = if vs = [||] then [||] else vvars in
    let tvars = if ts = [||] then [||] else tvars in
    let fn ch =
      Array.iteri (fun i v ->
          let t = vs.(i) in
          let sep = if i = 0 then "" else ", " in
          prnt ch "%s%s<-%a" sep (name_of v) VPtr.print t) vvars
    in
    let gn ch =
      Array.iteri (fun i v ->
          let t = ts.(i) in
          let sep = if i = 0 then "" else ", " in
          prnt ch "%s%s<-%a" sep (name_of v) Ptr.print t) tvars
    in
    prnt ch "%a[%t][%t]" pex t fn gn

(** Printing function for value nodes. *)
let pbcl : type a b. a sort -> Format.formatter -> (a, b) bndr_closure -> unit =
  fun s ch (funptr,vs,ts) ->
    let prnt = Format.fprintf in
    let pex = Print.ex in
    let (vvars,b) = unmbind funptr in
    let (tvars,b) = unmbind b in
    let (var,t)   = bndr_open b in
    let vvars = if vs = [||] then [||] else vvars in
    let tvars = if ts = [||] then [||] else tvars in
    let fn ch =
      Array.iteri (fun i v ->
          let t = vs.(i) in
          let sep = if i = 0 then "" else ", " in
          prnt ch "%s%s<-%a" sep (name_of v) VPtr.print t) vvars
    in
    let gn ch =
      Array.iteri (fun i v ->
          let t = ts.(i) in
          let sep = if i = 0 then "" else ", " in
          prnt ch "%s%s<-%a" sep (name_of v) Ptr.print t) tvars
    in
    prnt ch "%s.%a[%t][%t]" (name_of var) pex t fn gn


let print_v_node : Format.formatter -> v_node -> unit = fun ch n ->
  let prnt = Format.fprintf in
  let pex = Print.ex in
  match n with
  | VN_LAbs(b,l)   -> prnt ch "VN_LAbs(%a,%b)" (pbcl V) b (l <> NoLz)
  | VN_Cons(c,pv)  -> prnt ch "VN_Cons(%s,%a)" c.elt VPtr.print pv
  | VN_Reco(m)     -> let pelt ch (k, p) = prnt ch "%S=%a" k VPtr.print p in
                      prnt ch "VN_Reco(%a)" (Print.print_map pelt ":") m
  | VN_Defi(d)     -> prnt ch "VN_Defi(%s)" d.value_name.elt
  | VN_Scis        -> prnt ch "VN_Scis"
  | VN_Arry(k,n,l) -> prnt ch "VN_Arry(%a,%a)" (fun ch -> Prim.print_numb ch k) n
                        (print_list VPtr.print ",") l
  | VN_Numb(k,n)   -> prnt ch "VN_Numb(%a)" (fun ch -> Prim.print_numb ch k) n
  | VN_VWit(w)     -> prnt ch "VN_VWit(%a)" pex (none (VWit(w)))
  | VN_UWit(w)     -> prnt ch "VN_UWit(%a)" pex (none (UWit(w)))
  | VN_EWit(w)     -> prnt ch "VN_EWit(%a)" pex (none (EWit(w)))
  | VN_ESch(i,w)   -> prnt ch "VN_ESch(%a)" pex (none (ESch(V,i,w)))
  | VN_HApp(e)     -> let HO(s,f,a) = e in
                      prnt ch "VN_HApp(%a,%a)" pcl f pcl a
  | VN_UVar(v)     -> prnt ch "VN_UVar(%a)" pex (none (UVar(V,v)))
  | VN_Vari(x)     -> prnt ch "VN_Vari(%s)" (name_of x)
  | VN_Goal(v)     -> prnt ch "VN_Goal(%a)" pex v

(** Printing function for term nodes. *)
let print_t_node : Format.formatter -> t_node -> unit = fun ch n ->
  let prnt = Format.fprintf in
  let pex = Print.ex in
  match n with
  | TN_Valu(pv)    -> prnt ch "TN_Valu(%a)" VPtr.print pv
  | TN_Appl(pt,pu,l) ->
     prnt ch "TN_Appl(%a,%a,%b)" Ptr.print pt Ptr.print pu (l <> NoLz)
  | TN_MAbs(b)     -> prnt ch "TN_MAbs(%a)" (pbcl S) b
  | TN_Name(s,pt)  -> prnt ch "TN_Name(%a,%a)" pex s Ptr.print pt
  | TN_Proj(pv,l)  -> prnt ch "TN_Proj(%a,%s)" VPtr.print pv  l.elt
  | TN_Case(pv,m)  -> let pelt ch (k, b) =
                        prnt ch "%S → %a" k (pbcl V) b
                      in
                      let pmap = Print.print_map pelt "|" in
                      prnt ch "TN_Case(%a|%a)" VPtr.print pv pmap m
  | TN_Delm(pt)    -> prnt ch "TN_Delm(%a)" Ptr.print pt
  | TN_FixY(b,_)   -> prnt ch "TN_FixY(%a)" (pbcl T) b
  | TN_Prnt(s)     -> prnt ch "TN_Prnt(%S)" s
  | TN_UWit(w)     -> prnt ch "TN_UWit(%a)" pex (none (UWit(w)))
  | TN_EWit(w)     -> prnt ch "TN_EWit(%a)" pex (none (EWit(w)))
  | TN_ESch(i,w)   -> prnt ch "TN_ESch(%a)" pex (none (ESch(V,i,w)))
  | TN_HApp(e)     -> let HO(s,f,a) = e in
                      prnt ch "TN_HApp(%a,%a)" pcl f pcl a
  | TN_UVar(v)     -> prnt ch "TN_UVar(%a)" pex (none (UVar(T,v)))
  | TN_Vari(x)     -> prnt ch "TN_Vari(%s)" (name_of x)
  | TN_Goal(t)     -> prnt ch "TN_Goal(%a)" pex t
  | TN_Clck(pv)    -> prnt ch "TN_Clck(%a)" VPtr.print pv
  | TN_Oper(k,o,l) -> prnt ch "TN_Oper(%s" (Prim.op_name k o);
                      List.iter (prnt ch ",%a" VPtr.print) l; prnt ch ")"

let print_parents ch pars =
  MapKey.iter (fun _ s ->
      PtrSet.iter (Format.fprintf ch "%a " Ptr.print) s) pars

(** Printing the graph of a pool (useful for debugging the pool itself). *)
let print_graph : string -> Format.formatter -> pool -> unit = fun prefix ch po ->
  let { ts; vs; eq_map } = po in
  Format.fprintf ch "%s#### Nodes ####\n" prefix;
  let fn (k, n) =
    let b = if Timed.get po.time k.Ptr.bs then "*" else "" in
    let pars = let p = find (Ptr.V_ptr k) po in ptr_par p po.time in
    Format.fprintf ch "%s  %a%s\t→ %a [%a]\t\n" prefix VPtr.print k b
      print_v_node n print_parents pars
  in
  List.iter fn vs;
  Format.fprintf ch "%s---------------\n" prefix;
  let fn (k, n) =
    let f = if Timed.get po.time k.Ptr.fs then "+" else "" in
    let g = if Timed.get po.time k.Ptr.ns then "n" else "" in
    let pars = let p = find (Ptr.T_ptr k) po in ptr_par p po.time in
    Format.fprintf ch "%s  %a%s%s\t→ %a [%a]\t\n" prefix TPtr.print k f g
      print_t_node n print_parents pars
  in
  List.iter fn ts;
  Format.fprintf ch "%s#### Links ####\n" prefix;
  let fn (p1, p2) =
    let p3 = ptr_get p1 po.time in
    Format.fprintf ch "%s  %a\t→ %a (%a)\n" prefix
                   Ptr.print p1 Ptr.print p2 Ptr.print p3
  in
  List.iter fn eq_map;
  Format.fprintf ch "%s#### Ineq ####\n" prefix;
  let fn (p1, p2) =
    Format.fprintf ch "%s  %a != %a\n" prefix Ptr.print p1 Ptr.print p2
  in
  List.iter fn po.ineq;
  Format.fprintf ch "%s#### Orig ####\n" prefix;
  let fn (p, t) =
    Format.fprintf ch "%s  %a = %a\n" prefix Ptr.print p Print.ex t
  in
  List.iter fn po.os;
  Format.fprintf ch "%s###############" prefix

(** Printing of a pool as classes of equal terms. *)

type any_node = NV of v_node | NT of t_node

(** Nodes and original terms (as strings) of each class. A class is represented
    by the address of its root. *)
type classes =
  { nodes : (int, (Ptr.t * any_node) list) Hashtbl.t
  ; origs : (int, string list) Hashtbl.t }

let find_list tbl k = try Hashtbl.find tbl k with Not_found -> []
let add_list tbl k x = Hashtbl.replace tbl k (x :: find_list tbl k)

let class_of : Ptr.t -> pool -> int = fun p po -> ptr_adr (find p po)

let to_string pr x = Format.asprintf "%a" pr x

(** Distinct witnesses may be printed with the same name, we number them. *)
let number_duplicates : (int, string list) Hashtbl.t -> unit = fun origs ->
  let classes = Hashtbl.create 67 in
  Hashtbl.iter (fun k -> List.iter (fun s -> add_list classes s k)) origs;
  let number k s =
    if List.length (find_list classes s) > 1 then Printf.sprintf "%s#%d" s k
    else s
  in
  Hashtbl.filter_map_inplace (fun k l -> Some (List.map (number k) l)) origs

(** Test if a term contains pointers to nodes of the pool. *)
let has_ptr : term -> bool = fun t ->
  let open Iter in
  let iterator : type a. recall -> a ex loc -> unit = fun {default; _} e ->
    match e.elt with
    | VPtr _ | TPtr _ -> raise Exit
    | _               -> default e
  in
  let iterator = { iterator; doclosed = true; dofixpnt = true; doepsiln = false } in
  try iter iterator t; false with Exit -> true

let get_classes : pool -> classes = fun po ->
  let nodes = Hashtbl.create 67 and origs = Hashtbl.create 67 in
  let add_node p n = add_list nodes (class_of p po) (p, n) in
  List.iter (fun (p,n) -> add_node (Ptr.V_ptr p) (NV n)) po.vs;
  List.iter (fun (p,n) -> add_node (Ptr.T_ptr p) (NT n)) po.ts;
  let add_orig (p,t) =
    let k = class_of p po and s = to_string Print.ex t in
    if not (has_ptr t || List.mem s (find_list origs k)) then add_list origs k s
  in
  List.iter add_orig po.os;
  number_duplicates origs;
  { nodes ; origs }

(** Expression for the nodes without children. *)
let leaf_to_string : any_node -> string option = fun n ->
  let ex e = Some (to_string Print.ex (none e)) in
  match n with
  | NV (VN_VWit w)    -> ex (VWit w)
  | NV (VN_UWit w)    -> ex (UWit w)
  | NV (VN_EWit w)    -> ex (EWit w)
  | NV (VN_ESch(i,w)) -> ex (ESch(V,i,w))
  | NV (VN_UVar v)    -> ex (UVar(V,v))
  | NV (VN_Defi d)    -> ex (VDef d)
  | NV VN_Scis        -> ex Scis
  | NT (TN_UWit w)    -> ex (UWit w)
  | NT (TN_EWit w)    -> ex (EWit w)
  | NT (TN_ESch(i,w)) -> ex (ESch(T,i,w))
  | NT (TN_UVar v)    -> ex (UVar(T,v))
  | _                -> None

(** Name of a class: its shortest original term, or a term built from its nodes.
    The [depth] is limited because the graph may be cyclic. *)
let rec class_name : ?depth:int -> classes -> pool -> Ptr.t -> string =
  fun ?(depth=4) cl po p ->
  let k = class_of p po in
  let shortest s1 s2 = if String.length s2 < String.length s1 then s2 else s1 in
  match find_list cl.origs k with
  | s :: l            -> List.fold_left shortest s l
  | [] when depth = 0 -> "…"
  | []                ->
     let names = List.filter_map (fun (_,n) -> node_name depth cl po n)
                                 (find_list cl.nodes k) in
     match names with [] -> "?" | s :: _ -> s

and node_name : int -> classes -> pool -> any_node -> string option =
  fun depth cl po n ->
  let name p = class_name ~depth:(depth-1) cl po p in
  let vname p = name (Ptr.V_ptr p) in
  let paren s = if String.contains s ' ' then "(" ^ s ^ ")" else s in
  let print fmt = Format.kasprintf (fun s -> Some s) fmt in
  match n with
  | NV (VN_Cons(c,p))   -> print "%s[%s]" c.elt (vname p)
  | NV (VN_Reco m)      ->
     let field ch (l,p) = Format.fprintf ch "%s = %s" l (vname p) in
     print "{%a}" (print_list field ", ") (A.bindings m)
  | NT (TN_Appl(t,u,_)) -> print "%s %s" (name t) (paren (name u))
  | NT (TN_Proj(v,l))   -> print "%s.%s" (paren (vname v)) l.elt
  | NT (TN_Case(v,m))   ->
     print "case %s {%s}" (vname v) (String.concat "|" (A.keys m))
  | _                  -> leaf_to_string n

(** What blocks the evaluation of a node, if any. *)
let blocked_by : pool -> Ptr.t * any_node -> Ptr.t option = fun po (p,n) ->
  match p, n with
  | Ptr.T_ptr p, NT n when get_fs p po && not (get_ns p po) ->
     begin
       match n with
       | TN_Appl(_,u,_) when not (is_nobox u po) -> Some u
       | TN_Case(v,_)                            -> Some (Ptr.V_ptr v)
       | _                                       -> None
     end
  | _ -> None

let print_class : string -> Format.formatter -> classes -> pool -> int -> unit =
  fun prefix ch cl po k ->
  let nodes = find_list cl.nodes k in
  let p = fst (List.hd nodes) in
  let is_fun = List.exists (function (_,NV (VN_LAbs _)) -> true | _ -> false) in
  let terms = match find_list cl.origs k with
    | [] -> [class_name cl po p]
    | l  -> let len s1 s2 = compare (String.length s1) (String.length s2) in
            List.stable_sort len l
  in
  (* functions alone in their class are not informative *)
  if terms <> ["?"] && not (List.length terms = 1 && is_fun nodes) then
    begin
      Format.fprintf ch "%s  %s" prefix (String.concat " = " terms);
      if is_nobox p po then Format.fprintf ch " ↓"
      else
        begin
          let bls = List.filter_map (blocked_by po) nodes in
          let bls = List.map (class_name cl po) bls in
          let bls = List.sort_uniq String.compare bls in
          if bls <> [] then
            Format.fprintf ch "   (waiting for %s)" (String.concat ", " bls)
        end;
      Format.fprintf ch "\n"
    end

(** One line for each class of equal terms, then the inequalities. A term whose
    evaluation is blocked is followed by what it is waiting for. *)
let print_classes : string -> Format.formatter -> pool -> unit =
  fun prefix ch po ->
  let cl = get_classes po in
  let ks = Hashtbl.fold (fun k _ ks -> k :: ks) cl.nodes [] in
  Format.fprintf ch "%s#### Terms (↓: value) ####\n" prefix;
  List.iter (print_class prefix ch cl po) (List.sort compare ks);
  if po.ineq <> [] then
    Format.fprintf ch "%s#### Inequalities ####\n" prefix;
  let print_ineq (p1,p2) =
    Format.fprintf ch "%s  %s ≠ %s\n" prefix
      (class_name cl po p1) (class_name cl po p2)
  in
  List.iter print_ineq po.ineq;
  Format.fprintf ch "%s###############" prefix

let print_pool : string -> Format.formatter -> pool -> unit =
  fun prefix ch po ->
  if String.contains (Log.get_enabled ()) 'g' then print_graph prefix ch po
  else print_classes prefix ch po
