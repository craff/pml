(** Main parsing module. This module defines an [Earley] parser for the
    language. *)

open Pos
open Pacomb
open Extra
open Output
open Bindlib
open Typing
open Raw
open Priority

exception Unexpected_success of strloc
exception Missing_warning of strloc

let timed     = ref false
let recompile = ref false

(* Time to compile the files that are finished. *)
let compile_time = ref 0.0

let parsing_chrono = Chrono.create "parsing"

(* Characters in the literals, which end with the character [quote]. A literal is only one token, because it may be long. *)
let char_in quote =
  let normal = List.fold_left Charset.del Charset.full ['\\'; quote; '\r'; '\255'] in
  let escape (s, c) = Lex.appl (fun () -> c) (Lex.string s) in
  let digit = Lex.charset (Charset.from_string "0-9a-fA-F") in
  let code c d = Scanf.sscanf (Printf.sprintf "%c%c" c d) "%x" Char.chr in
  Lex.(alts (charset normal :: seq2 (string "\\x") (seq digit digit code) :: List.map escape
    ["\\\"", '"'; "\\'", '\''; "\\\\", '\\'; "\\n", '\n'; "\\t", '\t'; "\\r", '\r']))

let literal quote contents =
  let quote = Lex.char quote in Grammar.layout Blank.none (Grammar.term Lex.(seq2 quote (seq1 contents quote)))

(* String litteral. *)
let str_lit =
  let add b c = Buffer.add_char b c; b in
  literal '"' (Lex.appl Buffer.contents (Lex.star (char_in '"') (fun () -> Buffer.create 80) add))

(* Character litteral. *)
let char_lit = literal '\'' (char_in '\'')

(* Parser of a module path. *)

let%parser path_atom = (id::RE"[a-zA-Z0-9_]+") => id
let%parser path =
  (ps:: ~* ((p::path_atom) '.' => p)) (f::path_atom) => ps @ [f]

let path = Grammar.test_after (fun _ buf pos _ _ ->
               let (c,_,_) = Input.read buf pos in
               c <> '.') path

(* Parser for the contents of a goal. *)
let%parser goal_name = (s::RE"\\([^- \t\n\r]\\|\\(-[^}]\\)\\)+") => s
let%parser [@cache] goal =
  "{-" (str:: ~* goal_name) "-}" => String.trim (String.concat " " str)

module S = struct
  let id_charset = Charset.from_string "a-zA-Z0-9_'"
  let reserved = []
end

module Keyword = Keywords.Make(S)

(* Keywords. *)
let _assert_  = Keyword.create "assert"
let _assume_  = Keyword.create "assume"
let _because_ = Keyword.create "because"
let _bool_    = Keyword.create "bool"
let _by_      = Keyword.create "by"
let _case_    = Keyword.create "case"
let _check_   = Keyword.create "check"
let _close_   = Keyword.special "close"
let _corec_   = Keyword.create "corec"
let _deduce_  = Keyword.create "deduce"
let _delim_   = Keyword.create "delim"
let _def_     = Keyword.create "def"
let _else_    = Keyword.create "else"
let _eqns_    = Keyword.create "eqns"
let _eval_    = Keyword.create "try_eval"
let _false_   = Keyword.create "false"
let _fix_     = Keyword.create "fix"
let _for_     = Keyword.special "for"
let _force_   = Keyword.create "force"
let _fun_     = Keyword.create "fun"
let _if_      = Keyword.create "if"
let _include_ = Keyword.create "include"
let _infix_   = Keyword.special "infix"
let _know_    = Keyword.create "know"
let _lazy_    = Keyword.create "lazy"
let _let_     = Keyword.create "let"
let _of_      = Keyword.special "of"
let _open_    = Keyword.special "open"
let _parallel_ = Keyword.create "parallel"
let _primitive_ = Keyword.create "primitive"
let _axiom_   = Keyword.create "axiom"
let _extern_  = Keyword.create "extern"
let _print_   = Keyword.create "print"
let _prove_   = Keyword.create "prove"
let _qed_     = Keyword.create "qed"
let _rec_     = Keyword.create "rec"
let _restore_ = Keyword.create "restore"
let _save_    = Keyword.create "save"
let _try_     = Keyword.create "try"
let _finally_ = Keyword.create "finally"
let _with_    = Keyword.create "with"
let _set_     = Keyword.special "set"
let _show_    = Keyword.create "show"
let _showing_ = Keyword.create "showing"
let _sort_    = Keyword.special "sort"
let _such_    = Keyword.special "such"
let _suppose_ = Keyword.create "suppose"
let _take_    = Keyword.create "take"
let _that_    = Keyword.special "that"
let _then_    = Keyword.special "then"
let _true_    = Keyword.create "true"
let _type_    = Keyword.create "type"
let _update_  = Keyword.create "update"
let _young_   = Keyword.special "young" (* only after [update] *)
let _use_     = Keyword.create "use"
let _using_   = Keyword.create "using"
let _val_     = Keyword.create "val"
let _warning_ = Keyword.create "warning"

(* Identifiers. *)

(* These words are commands only when what follows can be an argument: [open f], [set auto …]. Otherwise they
   are names, for example in [t.open], in [{ open = 1 }], or in [f open]. *)
let is_command word next = match word with
  | "open" | "close" -> next <> "" && (next.[0] = '(' || (Char.lowercase_ascii next.[0] >= 'a' && Char.lowercase_ascii next.[0] <= 'z'))
  | "set"            -> List.mem next ["auto"; "log"; "keep_intermediate"]
  | _                -> false

(* The next word, or the next character. *)
let next_word buf pos =
  let rec skip buf pos = match Input.read buf pos with
    | ((' ' | '\t' | '\n' | '\r'), buf, pos) -> skip buf pos
    | _                                      -> (buf, pos) in
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' in
  let rec word acc buf pos = match Input.read buf pos with
    | (c, buf, pos) when is_letter c -> word (acc ^ String.make 1 c) buf pos
    | (c, _, _)                      -> if acc = "" then String.make 1 c else acc in
  let (buf, pos) = skip buf pos in word "" buf pos

let id =
  let id = Grammar.term (Lex.appl (fun id -> Keyword.check id; id)
      Regexp.(regexp (from_string "[a-zA-Z][a-zA-Z0-9_']*"))) in
  Grammar.test_after (fun id buf pos _ _ -> not (is_command id (next_word buf pos))) id
let uid =
  Grammar.term (Lex.appl (fun id -> Keyword.check id; id)
      Regexp.(regexp (from_string "[A-Z][a-zA-Z0-9_']*")))


let%parser num = (id::RE"[0-9]+")              => id

let%parser because = _using_ => () ; _by_ => () ; _because_ => ()
let%parser deduce  = _show_  => () ; _deduce_ => () ; _prove_ => ()

(* Is it [update young]? A variable [young] needs parentheses after [update]. *)
let update_only =
  let rec word s i buf pos =
    let (c, buf, pos) = Input.read buf pos in
    if i = String.length s then not (Charset.mem S.id_charset c)
    else c = s.[i] && word s (i+1) buf pos
  in
  Grammar.test_after (fun _ _ _ buf pos -> not (word "young" 0 buf pos)) _update_
let%parser update_young =
    _update_ _young_ => true
  ; update_only      => false

(* Infix *)
let reserved_infix = [ "≡"; "∈"; "="; "::" ]

let%parser minus =
  Grammar.test_after
    (fun _ buf pos _ _ ->
      let (c,_,_) = Input.read buf pos in
      not (c >= '0' && c <= '9'))
    ("-" => ())

let%parser infix_re = (s::RE"[^][(){}a-zA-Z0-9_'\";,. \n\t\r]+") =>
    (if s = "-" || List.mem s reserved_infix then Lex.give_up (); s)
  ; minus => "-"

let epsilon = 1e-6

let%parser rec infix =
  (s::infix_re) =>
    begin
      try
        let open Env in
        let {name; prio=p; asso; hiho} = Hashtbl.find infix_tbl s in
        let q = p -. epsilon in
        let (pl, pr) = match asso with
          | LeftAssoc  -> (p, q)
          | RightAssoc -> (q, p)
          | NonAssoc   -> (q, q)
        in
        let name = in_pos s_pos name in
        let sym = evari (Some s_pos) name in
        (pl,(sym, name,p,pr,hiho))
      with Not_found -> Lex.give_up ()
    end
; ((pl,(__,s,p,pr,ho))::infix) '_' (m::id) =>
    begin
      let m = evari (Some m_pos) (in_pos m_pos m) in
      let t = in_pos _pos (EProj(m,ref `T, s)) in
      (pl,(t, s,p,pr,ho))
    end

let%parser [@layout Blank.none] infix = (i::infix) => i

(* Located identifiers. *)
let%parser lid = (id::id)                  => in_pos _pos id
  ; '(' ((__,(__,id,__,__,__))::infix) ')' => id
let%parser luid =
    (id::uid)                              => in_pos _pos id
  ; _true_                                 => in_pos _pos "true"
  ; _false_                                => in_pos _pos "false"
(* A name in C, which may be a keyword here. *)
let%parser c_name = (id::RE"[a-zA-Z_][a-zA-Z0-9_]*") => id
let%parser lbid =
    (id::id)                               => in_pos _pos id
  ; _true_                                 => in_pos _pos "true"
  ; _false_                                => in_pos _pos "false"
let%parser lnum = (id::num)                => in_pos _pos id

(* A literal without the type of a number after it, and which is not the beginning of a
   decimal number. *)
let no_kind g =
  let digit c = c >= '0' && c <= '9' in
  Grammar.test_after
    (fun _ buf pos _ _ ->
      let (c, buf, pos) = Input.read buf pos in
      let (d, buf, pos) = Input.read buf pos in
      let (e, _, _) = Input.read buf pos in
      not (List.mem c ['u'; 'i'; 'f'; 'x'] || (c = '.' && digit d)
           || ((c = 'e' || c = 'E') && (digit d || ((d = '-' || d = '+') && digit e))))) g

(* Int. *)
let%parser int  = no_kind ((s::INT) => s)

(* Machine integer. *)
let%parser numb = (s::RE"-?[0-9]+[ui]\\(8\\|16\\|32\\|64\\)")
    => (try Prim.numb s with Failure _ -> Lex.give_up ())
  ; (s::RE"-?[0-9]+\\([.][0-9]*\\)?\\([eE][-+]?[0-9]+\\)?f\\(32\\|64\\)")
    => (try Prim.numb s with Failure _ -> Lex.give_up ())
  ; (s::RE"-?0x[0-9a-fA-F]+\\([.][0-9a-fA-F]*\\)?p[-+]?[0-9]+f\\(32\\|64\\)")
    => (try Prim.numb s with Failure _ -> Lex.give_up ())
  ; (c::char_lit)
    => (Prim.u8, Int64.of_int (Char.code c))

(* String, possibly with the type of the indexes: "abc" or "abc"i32. *)
let%parser [@layout Blank.none] str_index =
    (s::no_kind str_lit)                              => (s, Prim.u64)
  ; (s::str_lit) (i::RE"[ui]\\(8\\|16\\|32\\|64\\)")
    => (try (s, fst (Prim.numb (string_of_int (max 0 (String.length s - 1)) ^ i)))
        with Failure _ -> Lex.give_up ())

(* Annotations for the compiler. *)
let%parser annot = (s::RE"#\\(tailcons\\|tail\\|const\\)") => String.sub s 1 (String.length s - 1)
let%parser erased = () => false ; "#erased" => true

(* Bool. *)
let%parser bool = "true" => true ; "false" => false

(* Float. *)
let%parser float = (s::FLOAT) => s

(* Lowercase identifier or wildcard (located). *)
let%parser lid_wc =
    (id::lid) => id
  ; '_'       => in_pos _pos "_"

let%parser lid_opt =
    (id::lid) => in_pos _pos (Some id.elt)
  ; '_'       => in_pos _pos None

(* Some useful tokens. *)
let%parser elipsis = "⋯" => () ; "..." => ()
let%parser [@cache] infty   = "∞" => () ; "<inf>" => ()
let%parser arrow   = "→" => ()
(* The sign "ꜝ" is for the functions which are not deterministic. *)
let%parser effects = "⇒" => []
                   ; "→" => Effect.[CallCC]
                   ; "⇏" => Effect.[Loop]
                   ; "↛" => Effect.[Loop; CallCC]
let%parser nondet  = () => [] ; "ꜝ" => Effect.[NonDet] ; "!" => Effect.[NonDet]
let%parser impl    = (l::effects) (d::nondet) => Effect.known (d @ l)
let%parser scis    = "✂" => ()
let%parser equiv   = "≡" => () ; "==" => ()
let%parser nequiv  = "≠" => () ; "!=" => ()
let%parser neg_sym = "¬" => ()
let%parser prod    = "×" => ()
let%parser lambda  = "λ" => ()
let%parser langle  = "⟨" => ()
let%parser rangle  = "⟩" => ()
let%parser empty_s = "[.]" => () ; "∅" => ()
let%parser comma   = "," => ()
let%parser semi    = ";" => ()
let%parser column  = ":" => ()
let%parser simpl   = "↪" => ()
let%parser memb    = "∈" => ()
let%parser rest    = "|" => ()
let%parser cvg     = "↓" => ()

(* Such that. *)
let%parser _st_ = _such_ _that_ => ()

(* Optional negation symbol. *)
let%parser neg =
    ()      => true
  ; neg_sym => false

(* Optional "rec" annotation on a value definition. *)
let%parser v_rec =
    ()       => `Non
  ; _rec_    => `Rec

(* Optional "rec" / "corec" annotation on a type definition. *)
let%parser t_rec =
    ()      => `Non
  ; _rec_   => `Rec
  ; _corec_ => `CoRec

(* Optional elipsis for extensible records. *)
let%parser strict =
    ()          => true
  ; ';' elipsis => false

(* Equivalence / inequivalence symbol. *)
let%parser eq =
    equiv   => true
  ; nequiv  => false

type ps = Fs | As

(* Parser for sorts. *)
let%parser rec sort (p : ps) =
    ("ι" => () ; "<iota>"    => () ; "<value>"   => ()) => in_pos _pos sv
  ; ("τ" => () ; "<tau>"     => () ; "<term>"    => ()) => in_pos _pos ST
  ; ("σ" => () ; "<sigma>"   => () ; "<stack>"   => ()) => in_pos _pos SS
  ; ("ο" => () ; "<omicron>" => () ; "<prop>"    => ()) => in_pos _pos SP
  ; ("κ" => () ; "<kappa>"   => () ; "<ordinal>" => ()) => in_pos _pos SO
  ; (id::id)                                     => in_pos _pos (SVar(id))
  ; "(" (s::sort Fs) ")"                         => s
  ; (p<=Fs) (s1::sort As) arrow (s2::sort Fs)    => in_pos _pos (SFun(s1,s2))

(* Entry point for sorts. *)
let sort = sort Fs

(* Auxiliary parser for sort arguments. *)
let%parser s_arg  = (id::lid) (so:: ~? (column (s::sort) => s))   => (id,so)
let%parser s_lst  = (l:: ~+ [comma] s_arg)                        => l
let%parser s_args = (l:: ~? [[]] (langle (l::s_lst) rangle => l)) => l

let get_infix_prio u =
  match u.elt with EInfx(_,p) -> p
                 | _ -> 0.0

let (<<=) = fun p1 p2 ->
  match p1, p2 with
  | _     , HO     -> true
  | Any   ,_       -> true
  | Prp p1, Prp p2 -> p1 <= p2
  | Trm p1, Trm p2 -> p1 <= p2
  | Stk   , Stk    -> true
  | Ord p1, Ord p2 -> p1 <= p2
  | _     , _      -> false

(* Can this term be a proposition, which means that it is true? *)
let is_boolean t = match t.elt with
  | EVari _ | EHOAp _ | EUnit -> false
  | _                         -> true
let no_infix t = match t.elt with EInfx(t,_) -> t | _ -> t

(* Parser for expressions. *)
let%parser rec expr (m : mode) =
  (* Any (higher-order function) *)
    (e::ho_fun)                          => e
  (* Higher-order application *)
  ; (m <> Ord E) (e::ho_app)             => e
  (* Variable *)
  ; (e::expr_var)                        => e
  (* Parenthesis *)
  ; (e::expr_par (reset m))              => e

  ; (m <<= Prp A) (e::prop_atom)  => e
  ; (m <<= Prp A) (e::cond false (m = Any))
                                         => in_pos _pos (ERest(None,e))

  ; (m <<= Prp F) (e::prop_full)         => e
  ; (m <<= Prp P) (e::prop_prod)         => e
  ; (m <<= Prp M) (e::prop_mem)          => e
  ; (m <<= Prp R) (e::prop_rest)         => e
  (* Proposition / Term (empty product / empty record) *)
  ; (m <<= HO) "{" "}" (* HO level to avoid ambiguity *)
      => in_pos _pos EUnit

  ; (m <<= Trm I) (t::term_infix)        => t
  ; (m <<= Trm A) (t::term_atom)         => t
  ; (m <<= Trm S) (t::term_seq)          => t
  ; (m <<= Trm R) (t::term_repl)         => t
  ; (m <<= Trm P) (t::term_appl)         => t

  (* Ordinal (infinite) *)
  ; (m <<= Ord E) infty                  => in_pos _pos EConv
  ; (m <<= Ord F) (o::ord_full)          => o

  (* Goal (term or stack) *)
  ; (m <<= Stk || m <<= Trm A) (s::goal) => in_pos _pos (EGoal(s))

and [@cache] ho_fun =
  "(" (x::lid) ":" (s::sort) "↦" (e::any) ")"
      => in_pos _pos (EHOFn(x,s,e))

and [@cache] ho_app =
    (e::expr HO) (args::ho_args)
      => in_pos _pos (EHOAp(e, new_sort_uvar None, args))
  ; "ψ"
      => in_pos _pos ECPsi

and [@cache] expr_var =
    (id::lid) (s:: ~? ('^' (e::expr (Ord E)) => e))
      => begin
           match s with
           | None   -> evari (Some _pos) id
           | Some s -> let id = in_pos id.pos (id.elt ^ "#") in
                       let x = evari (Some id_pos) id in
                       in_pos _pos (EHOAp(x, new_sort_uvar None, [s]))
         end

and [@cache] expr_par m =
    '(' (e::(expr (reset m))) ')'
      => (match e.elt  with
          | EInfx(e,_) -> e
          (* a term used as a proposition: the parentheses are the ones of the term *)
          | ERest(None,EEquiv(t,true,{elt = ECons(_,None); pos}))
               when not (has_pos pos) && is_boolean (no_infix t) -> Lex.give_up ()
          | _          -> e)

and [@cache] prop_atom =
  (* Proposition (boolean type) *)
    _bool_
      => p_bool (Some _pos)
  (* Proposition (non-empty product) *)
  ; '{' (fs::~+ [semi] ((l::lid) ':' (a::prop) => (l,a))) (s::strict) '}'
      => in_pos _pos (EProd(fs,s))
  (* Proposition (extensible empty record) *)
  ; '{' elipsis '}'
      => in_pos _pos (EProd([],false))
  (* Proposition (disjoint sum) *)
  ; '[' (fs::~+ [semi] ((l::lbid) (a::~? (_of_ (a::prop) => a)) => (l,a))) ']'
      => in_pos _pos (EDSum(fs))
  (* empty type *)
  ; empty_s
      => in_pos _pos (EDSum [])
  (* Proposition (set type) *)
  ; '{' (x::lid) "∈" (a::prop) '}'
      => esett _pos x a

and [@cache] ord_full =
  (* Ordinal (successor) *)
    (o::ordinal) "+ₒ" (n::int)
      => in_pos _pos (ESucc(o,n))

and [@cache] prop_prod =
  (* Proposition (tuple type) *)
    (a::expr (Prp R)) (bs:: ~+ (prod (b::expr (Prp R)) => b))
      => tuple_type _pos (a::bs)

and [@cache] prop_mem =
  (* Proposition (membership) *)
    (t::expr (Trm I)) memb (a::expr (Prp M))
      => in_pos _pos (EMemb(t,a))

and [@cache] prop_rest =
  (* Proposition (restriction) *)
    (a::expr (Prp M)) (es::~+ (rest (e::cond true false) => e))
      => List.fold_left (fun a e -> in_pos _pos (ERest(Some a,e))) a es
  (* Proposition (implication) *)
  ; (e::cond true false) simpl (a::expr (Prp M))
      => in_pos _pos (EImpl(e, Some a))

and [@cache] prop_full =
  (* Proposition (implication) *)
    (a::expr (Prp P)) (t::impl) (b::prop)
    => in_pos _pos (EFunc(t,a,b,NoLz))
  ; (a::expr (Prp P)) "⊂" (b::expr (Prp P))
    => (match a.elt with
        (* [assert ¬ A ⊂ B] *)
        | ERest(None, EEquiv(_,true,{elt = ECons({elt = "false"; _}, None); _})) -> Lex.give_up ()
        | _ -> in_pos _pos (ESubt(a,b)))
  ; _lazy_ (d::nondet) langle (b::prop) rangle
      => (let absent = if d = [] then Effect.[CallCC; NonDet] else [CallCC] in
          let t = Effect.create ~present:d ~absent () in
          in_pos _pos (EFunc(t,in_pos _pos (EProd([],true)), b, Lazy)))
  ; _primitive_ langle (id::lid) rangle
      => in_pos _pos (EMach(id.elt))
  ; _primitive_ langle (id::lid) ',' (i::prop) ',' (a::prop) rangle
      => (match List.assoc_opt id.elt Prim.shapes with
          | Some s -> in_pos _pos (EArra(s,i,a))
          | None   -> Lex.give_up ())
  ; _parallel_ (d::nondet) langle (b::prop) rangle
      => (let t = Effect.known d in
          in_pos _pos (EFunc(t,in_pos _pos (EProd([],true)), b, Parallel)))
  (* Proposition (universal quantification) *)
  ; "∀" (x::lid) (xs::~* lid) (s::~? (':' (s::sort) => s)) ',' (a::prop)
      => euniv _pos x xs s a
  (* Proposition (dependent function type) *)
  ; "∀" (x::lid) (xs::~* lid) "∈" (a::prop) ',' (b::prop)
      => euniv_in _pos x xs a b
  (* Proposition (existential quantification) *)
  ; "∃" (x::lid) (xs::~* lid) (s::~? (':' (s::sort) => s)) ',' (a::prop)
      => eexis _pos x xs s a
  (* Proposition (dependent pair) *)
  ; "∃" (x::lid) (xs::~* lid) "∈" (a::prop) ',' (b::prop)
      => eexis_in _pos x xs a b
  (* Proposition (least fixpoint) *)
  ; "μ" (o:: ~? [none EConv] ('_' (o::ordinal) => o))
      ((x,s)::s_arg) ',' (a::any)
      => (let s = match s with Some s -> s
                             | None -> new_sort_uvar (Some x) in
          in_pos _pos (EFixM(s,o,x,a)))
  (* Proposition (greatest fixpoint) *)
  ; "ν" (o:: ~? [none EConv] ('_' (o::ordinal) => o))
      ((x,s)::s_arg) ',' (a::any)
      => (let s = match s with Some s -> s |
                               None -> new_sort_uvar (Some x) in
          in_pos _pos (EFixN(s,o,x,a)))

and [@cache] term_atom  =
    (* Term (lambda abstraction) *)
    _fun_ (args::~+ ((e::erased) (a::arg) => (e,a))) '{' (t::term) '}'
      => (let t = annotated_args args t in
          let args = List.map snd args in
          in_pos _pos (ELAbs((List.hd args, List.tl args),t,NoLz)))
  (* Term (printing) *)
  ; _print_ (s::str_lit)
      => in_pos _pos (EPrnt(s))
  (* Term (type coersion) *)
  ; "(" (t::term) ":" (a::prop) ")"
      => in_pos _pos (ECoer(new_sort_uvar None,t,a))
  (* Term (constructor) *)
  ; (c::lbid) (t:: ('[' (t::inner_prod) ']' => t))
      => in_pos _pos (ECons(c, Some (t, ref `T)))
  ; (c::(_true_ => "true" ; _false_ => "false"))
      => in_pos _pos (ECons(in_pos _pos c, None))
  (* Term (array, possibly with its first index) *)
  ; "[|" (b::~? ((n::numb) ':' => (if (fst n).Prim.float then Lex.give_up (); n))) (l::~* [comma] term) "|]"
      => array _pos b l
  (* Term (array of characters) *)
  ; ((s,k)::str_index)
      => str _pos k s
  (* Term (empty list) *)
  ; '[' ']'
      => v_nil _pos
  (* Term ("int") *)
  ; (n::int)
      => from_int _pos n
  (* Term (record) *)
  ; "{" (fs::~+ [comma] field) "}"
      => (match fs with [(_,None)] -> Lex.give_up () | _ -> record _pos fs)
  (* Term (copy of a record, with other fields) *)
  ; "{" (t::term) _with_ (fs::~+ [comma] field) "}"
      => in_pos _pos (EPatt (lazy (record_with _pos Env.fields t fs)))
  (* Term (tuple) *)
  ; '(' (t::term) "," (ts::~+ [comma] term) ')'
      => tuple_term _pos (t::ts)
  (* Term (scisors) *)
  ; scis
      => in_pos _pos EScis
  ; "χ"
    => (let clk _pos =
         in_pos _pos (EClck(in_pos _pos (EVari(none "x",_sv))))
       in
       in_pos _pos (ELAbs (((in_pos _pos "x",None), []),
                           clk _pos, NoLz)))
  (* Term (errors, with the function of lib/error.pml) *)
  ; _try_ (f::lid) '{' (t::term) '}' _with_ (h::handler) (v::~? (_finally_ '{' (v::term) '}' => v))
      => try_with _pos f t h v
  (* Term (mu abstraction) *)
  ; _save_ (arg::lid) '{' (t::term) '}'
      => in_pos _pos (EMAbs(arg,t))
  (* Term (projection) *)
  ; (t::expr (Trm A)) "." (l::((l::lid) => l ; (l::lnum) => l))
      => in_pos _pos (EProj(t, ref `T, l))
  (* Term (case analysis) *)
  ; _case_ (e::erased) (t::term) '{'
      (ps::~* ((~? '|') (p::patt) arrow (t::term) => (p,t)))
      '}'
      => (let t = pattern_matching _pos t ps in
          if e then in_pos _pos (EAnno("erased", _pos, t)) else t)
  (* Term (case analysis with patterns inside patterns, or for several values) *)
  ; _case_ (e::erased) (t::term) '{'
      (ps::~+ ((~? '|') (p::pattern) arrow (t::term) => (p,t)))
      '}'
      => (if List.for_all (fun (p,_) -> Patterns.is_simple p) ps then Lex.give_up ();
          let t = in_pos _pos (EPatt (lazy
            (Patterns.translate _pos Env.constructors [t] (List.map (fun (p,t) -> ([p],t)) ps)))) in
          if e then in_pos _pos (EAnno("erased", _pos, t)) else t)
  (* Term (case analysis for a machine integer) *)
  ; _case_ (t::term) '{' (~? '|') zero64 arrow (z::term)
                         (~? '|') (x::succ64) arrow (s::term) '}'
      => case64 _pos t z x s
  ; _case_ (t::term) '{' (~? '|') (x::succ64) arrow (s::term)
                         (~? '|') zero64 arrow (z::term) '}'
      => case64 _pos t z x s
  (* Term (machine integers) *)
  ; _primitive_ (id::lid)
      => in_pos _pos (EOper(id.elt))
  ; ((k,n)::numb)
      => in_pos _pos (ENumb(k,n))
  (* Term (equations that are not proved) *)
  ; _axiom_
      => in_pos _pos (EHint(none Ast.Axiom, in_pos _pos EUnit))
  (* Term ("QED" tactic) *)
  ; _qed_
      => qed _pos
  (* Term (fixpoint) *)
  ; _fix_ (arg::arg) '{' (t::term) '}'
      => (let (a,ao) = arg in
         let t = in_pos _pos (EFixY(a,t)) in
         let t = match ao with
           | None -> t
           | Some ty -> in_pos _pos (ECoer(new_sort_uvar None,t,ty))
         in
         t)

and [@cache] inner_prod =
    (t::(expr (Trm R))) => t
    (* Term (record) *)
  ; (fs::~+ [comma] field)
    => (if List.for_all (fun (_,x) -> x = None) fs then Lex.give_up ();
        record _pos fs)
  (* Term (tuple) *)
  ; (t::term) "," (ts::~+ [comma] term)
    => tuple_term _pos (t::ts)

and [@cache] term_appl =
  (* Term (application) *)
    (t::expr (Trm P)) (u::expr (Trm A))
      => in_pos _pos (EAppl(t,u,NoLz))
  ; _force_ (t::expr (Trm A))
      => in_pos _pos (EAppl(t,in_pos _pos (EReco []),Lazy))

and [@cache] term_opt_brace =
    (e::expr (Trm R)) => e
 ; '{' (t::term) '}' => t

and [@cache] term_repl =
  (* Term (replacement) *)
    _check_ (u::term_opt_brace) _for_ (t::term_opt_brace) (b::~? justification)
      => in_pos _pos (ERepl(t,u,b))
  (* Term (totality by purity) *)
  ; _delim_ (u::term_opt_brace)
      => in_pos _pos (EDelm(u))
  (* Term (lazy) *)
  ; _lazy_ (t::term_opt_brace)
      => (let unit = Some(in_pos _pos (EProd([],true))) in
          in_pos _pos (ELAbs(((in_pos _pos "_", unit), []),t,Lazy)))
  ; _parallel_ (t::term_opt_brace)
      => (let unit = Some(in_pos _pos (EProd([],true))) in
          in_pos _pos (ELAbs(((in_pos _pos "_", unit), []),t,Parallel)))
  (* Term (conditional) *)
  ; _if_ (c::term) '{' (t::term) '}' _else_ (e::term_opt_brace)
      => if_then_else _pos c t e
  ; _if_ (c::term) _then_ (t::term_opt_brace) _else_ (e::term_opt_brace)
      => if_then_else _pos c t e
  (* Term (written in the block of an old record) *)
  ; (young::update_young) (r::expr (Trm A)) (t::term_opt_brace)
      => update _pos young r t
  (* Term ("show" tactic) *)
  ; deduce (a::prop) (p::~? justification)
      => show _pos a p
  (* Term ("show" tactic, sequences of eqns) *)
  ; deduce (a::term) (eqns::~+( equiv
                           (b::expr (Trm R))
                           (p::~? justification)
                              => (_pos,b,p)))
      => (if List.length eqns <= 1 then Lex.give_up ();
         equations _pos a_pos a eqns)
  (* Term ("use" tactic) *)
  ; _use_ (t::expr (Trm R))
    => use _pos t
  ; _eval_ (t::expr (Trm R))
      => eval _pos t
  ; lambda (args::~+ arg) '.' (t::expr (Trm I))
      => in_pos _pos (ELAbs((List.hd args, List.tl args),t,NoLz))

and [@cache] term_seq =
    _take_ (args::~+ arg) ';' (t::expr (Trm S))
      => in_pos _pos (ELAbs((List.hd args, List.tl args),t,NoLz))
  ; _suppose_ (props::~+ [comma] (expr (Prp F))) ';' (t::expr (Trm S))
      => suppose _pos props t
  (* Term (let binding) *)
  ; _let_ (r::v_rec) (e::erased) (arg::let_arg) '='
          (t::expr (Trm R)) ';' (u::expr (Trm S))
      => (let u = match (e, arg) with
            | (false, _)              -> u
            | (_, `LetArgVar(id,_))   -> in_pos u.pos (EAnno("erased", id.pos, u))
            | _                       -> Lex.give_up ()
          in
          let_binding _pos r arg t u)
  (* Local definition *)
  ; _def_ (id::lid) (args::s_args) (s::~?(':' (s::sort) => s)) '=' (e::any)
          ';' (u::expr (Trm S))
      => local_expr_def _pos id args s e u
  (* local definition of a proposition (special case of expression). *)
  ; _type_ (r::t_rec) (id::lid) (args::s_args) '='
          (e::prop) ';' (u::expr (Trm S))
      => local_type_def _pos r id args e u
  (* Term (sequencing). *)
  ; (t::expr (Trm R)) ';' (u::expr (Trm S))
      => in_pos _pos (ESequ(t,u))
  (* Term ("showing" tactic) *)
  ; _showing_ (a::expr (Prp R)) (q::~? justification) ';' (p::expr (Trm S))
      => showing _pos a q p
  (* Term ("assume"/"know" tactic) *)
  ; (ass::(_assume_ => true; _know_ => false)) (a::expr (Trm R))
         (q::~? justification) ';' (p::expr (Trm S))
      => assume _pos ass a q p
  (* Term (auto lvl) *)
  ; _set_ (l::set_param) ';' (t::expr (Trm S))
      => in_pos _pos (EHint(in_pos l_pos (Ast.LSet(l)),t))
  (* Term (let such that) *)
  ; _let_ (vs::s_lst) _st_ (x::lid_wc) ':' (a::prop) ';' (u::expr (Trm S))
      => esuch _pos vs x a u
  ; _close_ (lids :: ~+ lid) ';' (u::expr (Trm S))
      => ehint _pos (in_pos lids_pos (Ast.Close(true,lids))) u
  ; _open_  (lids :: ~+ lid) ';' (u::expr (Trm S))
      => ehint _pos (in_pos lids_pos (Ast.Close(false,lids))) u
  (* Checking subtyping *)
  ; _check_ (v:: ~? ((v::expr (Trm R)) ':' => v)) (p::prop) ';' (t::expr (Trm S))
      => in_pos _pos (EChck(new_sort_uvar None,v,p,t))

and [@cache] term_iprio =
  (t::expr (Trm I)) => (get_infix_prio t,t)

and [@cache] term_infix =
  (* Term (name) *)
    _restore_ (s::stack) (t::expr (Trm P))
      => in_pos _pos (EName(s,t))
  (* Term (annotation for the compiler) *)
  ; (a::annot) (t::expr (Trm P))
      => in_pos _pos (EAnno(a, t.pos, t))
  (* Term (infix symbol) *)
  ; ((pl',t)>:term_iprio)
      (s::(s::"::" => (let p = 5.0 in
                       if pl' > p -. epsilon then Lex.give_up ();
                       s)))
      ((pr',u)::term_iprio)
    => (let p = 5.0 in
        if pr' > p then Lex.give_up ();
        let t =
          in_pos _pos (ECons(in_pos s_pos "Cons",
            Some (record _pos [(none "hd", Some t)
                              ; (none "tl", Some u)], ref `T)))
        in
        in_pos _pos (EInfx(t,p)))
  ; ((pl',t)>:term_iprio)
      ((s,__,p,pr,ho)::((pl,i)::infix =>
                          (if pl' > pl then Lex.give_up (); i)))
      ((pr',u)::term_iprio)
    => (if pr' > pr then Lex.give_up ();
        let t =
          if ho then
            let sort = none (SFun(_st, none (SFun(_st,_st)))) in
            in_pos _pos (EHOAp(s, sort, [t;u]))
          else
            let st = in_pos (Pos.merge t.pos s.pos) (EAppl(s,t,NoLz)) in
            in_pos _pos (EAppl(st,u,NoLz)) in
        in_pos _pos (EInfx(t,p)))

and justification = because (p::term_opt_brace) => p

and [@cache] cond opt any =
    (opt = true) (t::expr (Trm I))
            => (let u = none (ECons(none "true", None))
               in EEquiv(t,true,u))
  ; (opt = false && any = false) (t::expr (Trm I)) =>
      begin
         if not (is_boolean t) then Lex.give_up ();
         let u = none (ECons(none "true", None)) in
         EEquiv(t,true,u)
      end

  ; (t::expr (Trm I)) (b::eq) (u::expr (Trm I))
            => EEquiv(t,b,u)
  ; (t::expr (Trm I)) cvg
            => ENoBox(t)
  ; neg_sym (t::expr (Trm I))
            => EEquiv(t,true,none (ECons(none "false", None)))

and ho_args = langle (l:: ~+ [comma] any) rangle => l

(* Variable with optional type. *)
and arg_t = (id::lid) (ao::~? (":" (a::prop) => a)) => (id,ao)

(* Function argument. *)
and arg =
    (id::lid_wc)                       => (id, None  )
  ; "(" (id::lid_wc) ":" (a::prop) ")" => (id, Some a)

and field_nt =
    (a::arg_t)               => (fst a, a)
  ; (l::lid) '=' (a::arg_t) => (l    , a)

(* Argument of let-binding. *)
and let_arg =
    (id::lid_wc) (ao::~? (':' (a::prop) => a))   => `LetArgVar(id,ao)
  ; '{' (fs::~+ [comma] field_nt) '}'              => `LetArgRec(fs)
  ; '(' (f::arg_t) ',' (fs::~+ [comma] arg_t) ')' => `LetArgTup(f::fs)

(* Argument of let-binding inside []. *)
and let_arg_inner =
    (l::let_arg)                           => l
  ; (fs::~+ [comma] field_nt)               =>
      (if List.for_all (fun (x,y) -> fst y == x) fs then Lex.give_up ();
       `LetArgRec(fs))
  ; (f::arg_t) ',' (fs::~+ [comma] arg_t)  => `LetArgTup(f::fs)

(* Record field. *)
and field = (l::lid) (t::~? ("=" (t::expr (Trm R)) => t)) => (l,t)

(* Pattern. *)
and patt =
    '[' ']'                        => (in_pos _pos "Nil"  , None)
  ; (x::lid_wc) "::" (y::lid_wc) => (
      let fs = [(none "tl", (y, None)); (none "hd", (x, None))] in
      (in_pos _pos "Cons", Some (`LetArgRec fs)))
  ; (c::lbid) (arg::('[' (a::let_arg_inner) ']' => a))
                                   => (c                  , Some arg )
  ; (c::luid)
                                   => (c                  , None )
  ; "0"                            => (in_pos _pos "Zero" , None)

(* What replaces the result of [try]: for a variable, or for patterns. *)
and handler =
    (x::lid_wc) '{' (t::term) '}'  => (x, t)
  ; '{' (ps::~+ ((~? '|') (p::pattern) arrow (t::term) => (p,t))) '}' =>
      (let x = in_pos _pos "$error" in
       let lines = List.map (fun (p,t) -> ([p],t)) ps in
       (x, in_pos _pos (EPatt (lazy (Patterns.translate _pos Env.constructors [evari None x] lines)))))

(* Pattern with other ones inside. *)
and pattern =
    (p::pattern_atom)                       => p
  ; (p::pattern_atom) "::" (q::pattern)     =>
      Patterns.(Cons(in_pos _pos "Cons", Some (Record [(none "hd", p); (none "tl", q)])))

and pattern_atom =
    (x::lid_wc)                             =>
      (* the constructors begin with a capital letter *)
      (if x.elt.[0] >= 'A' && x.elt.[0] <= 'Z' then Lex.give_up (); Patterns.Var(x, None))
  ; '[' ']'                                 => Patterns.Cons(in_pos _pos "Nil", None)
  ; "0"                                     => Patterns.Cons(in_pos _pos "Zero", None)
  ; (n::numb)                               => (if (fst n).Prim.float then Lex.give_up (); Patterns.Number(in_pos _pos n))
  ; (c::luid)                               => Patterns.Cons(c, None)
  ; (c::lbid) '[' (p::pattern_inner) ']'    => Patterns.Cons(c, Some p)
  ; '{' (fs::~+ [comma] pattern_field) '}'  => Patterns.Record fs
  ; '(' (p::pattern) ')'                    => p
  ; '(' (x::lid_wc) ':' (a::prop) ')'       => Patterns.Var(x, Some a)
  ; '(' (t::pattern_tuple) ')'              => t

and pattern_tuple = (p::pattern) ',' (ps::~+ [comma] pattern) =>
  Patterns.Record (List.mapi (fun i p -> (none (string_of_int (i+1)), p)) (p::ps))

and pattern_field =
    (l::lid)                                => (l, Patterns.Var(l, None))
  ; (l::lid) '=' (p::pattern)               => (l, p)

(* Inside a constructor, the parentheses and the braces are not necessary. *)
and pattern_inner =
    (p::pattern)                            => p
  ; (t::pattern_tuple)                      => t
  ; (fs::~+ [comma] pattern_field)          =>
      (if List.for_all (fun (l,p) -> match p with Patterns.Var(x,None) -> x == l | _ -> false) fs then Lex.give_up ();
       Patterns.Record fs)

(* Patterns 0u64 and p + 1u64. *)
and zero64 = (n::numb) => if n <> (Prim.u64, 0L) then Lex.give_up ()
and succ64 = (x::lid_wc) "+" (n::numb) => (if n <> (Prim.u64, 1L) then Lex.give_up (); x)

(* Common entry points. *)
and term    = expr (Trm F)
and prop    = expr (Prp F)
and stack   = expr Stk
and ordinal = expr (Ord F)
and any     = expr Any

and verbosity = "verbose" => true ; "silent" => false

and level = (n::int) => Some n ; "?" => None

(* Set general parameters *)
and set_param =
    "auto" (c::level) (t::level)                => Ast.Alvl{t;c;verbose=None}
  ; "auto" (c::level) (t::level) (v::verbosity) => Ast.Alvl{t;c;verbose=Some v}
  ; "auto" (v::verbosity)                       => Ast.Verbose_auto v
  ; "log"  (s::str_lit)      => Ast.Logs(s)
  ; "keep_intermediate"
           (b::bool)         => Ast.Keep(b)

let%parser oc = () => None ; _close_ => Some true; _open_ => Some false

let%parser check =
    ()  => Yes
  ; "?" => Maybe
  ; "¬" => No

(* Settings that can be changed in a file. *)
let get_settings () =
  (* a copy, as the fields are mutable *)
  (Typing.{ default_auto_lvl with v = default_auto_lvl.v },
   !Equiv.keep_intermediate)

let set_settings (Typing.{t;c;v}, keep) =
  Typing.default_auto_lvl.t <- t;
  Typing.default_auto_lvl.c <- c;
  Typing.default_auto_lvl.v <- v;
  Equiv.keep_intermediate := keep

(* Those of the command line, computed before the first file is read. *)
let default_settings = lazy (get_settings ())

let sys_if (names, test) ds rest () =
  System_if(names, List.map (fun d -> d ()) (if test () then ds else rest))

(* Toplevel item. *)
let%parser rec toplevel =
  (* Definition of a new sort. *)
    _sort_ (id::lid) '=' (s::sort)
      => (fun () -> sort_def id s)

  (* Definition of an expression. *)
  ; _def_  (id::lid) (args::s_args) (s::~?(':' (s::sort) => s)) '=' (e::any)
      => (fun () -> expr_def id args s e)

  (* Definition of a proposition (special case of expression). *)
  ; _type_ (r::t_rec) (id::lid) (args::s_args) '=' (e::prop)
      => (fun () -> type_def _pos r id args e)

  (* Definition of a value (to be computed). *)
  ; _val_ (r::v_rec) (l::(() => false ; "#loop" => true)) (oc::oc) (ch::check)
          (id::lid_opt) ':' (a::prop) '=' (t::term)
      => (let t = if l then loop_annot t else t in
          fun () -> val_def r id ch oc a t)

  (* Definitions for some systems. The other ones are parsed, but not checked. *)
  ; "#if" (c::cond) (ds::~* toplevel) (rest::sys_else)
      => sys_if c ds rest

  (* A type of C, whose values are only used by C. *)
  ; _extern_ (h::str_lit) _type_ (id::lid) '=' (c::((c::c_name) => c ; (c::str_lit) => c))
      => (fun () -> Extern_type(h, id, c))

  (* A function of C, or an expression without arguments. *)
  ; _extern_ (h::str_lit) _val_ (id::lid) ':' (a::prop)
          (c::~? ('=' (c::( (c::c_name) => (c, true) ; (c::str_lit) => (c, false) )) => c))
      => (let (c, is_call) = Option.default (id.elt, true) c in
          fun () -> Extern_def(h, id, a, c, is_call))

  (* Check of a subtyping relation. *)
  ; _assert_ (ch::check) (a::prop) (t::~? ('=' (t::term) => t))
      => (let t = match t with
            | Some t -> t
            | None -> idt_term a.pos
          in
          fun () -> val_def `Non (in_pos _pos None) ch None a t)

  (* Inclusion of a file. *)
  ; _include_ (p::path)
      => (let fn = Env.find_module p in
         load_infix fn; fun () -> Include fn)

  ; _set_ (l::set_param)
      => (fun () -> Glbl_set l)

  (* A definition that must print a warning, which is not shown. *)
  ; _warning_ (s::str_lit) (d::toplevel)
      => (fun () -> Warning(in_pos s_pos s, d ()))

  ; _infix_ '(' (s::infix_re) ')' '=' (name::id)
      (hiho::~? [false] ("⟨" "⟩"=>true))
      "priority" (prio::float)
      (asso::( "left"  => Env.LeftAssoc
             ; "right" => Env.RightAssoc
             ; "non"   => Env.NonAssoc ))
               "associative"
    => (let infix = Env.{name;prio;asso;hiho} in
        Hashtbl.replace Env.infix_tbl s infix;
        fun () -> Infix(s,infix))

  ; _close_ (lids :: ~+ lid)
    => (fun () -> clos_def true lids)

  ; _open_ (lids :: ~+ lid)
    => (fun () -> clos_def false lids)

and sys_else =
    "#endif"                                          => []
  ; "#else" (ds::~* toplevel) "#endif"                => ds
  ; "#elif" (c::cond) (ds::~* toplevel) (r::sys_else) => [sys_if c ds r]

(* A test of the system: the names in it, and its value. *)
and cond =
    (c::cond_and)                                   => c
  ; (c::cond) "||" (d::cond_and)                    => (fst c @ fst d, fun () -> snd c () || snd d ())
and cond_and =
    (c::cond_atom)                                  => c
  ; (c::cond_and) "&&" (d::cond_atom)               => (fst c @ fst d, fun () -> snd c () && snd d ())
and cond_atom =
    (id::c_name)                                    => ([id], fun () -> System.is id)
  ; neg_sym (c::cond_atom)                          => (fst c, fun () -> not (snd c ()))
  ; '(' (c::cond) ')'                               => c

(* Entry point of the parser. *)
and entry = (l::~* toplevel) => l

(* The value [id] with the type [a] and the definition [t]. *)
and define nodep memo id ch oc a t =
  let verbose = (!verbose > Quiet) && nodep in
  let open Env in
  begin try
    let memo = if !use_memo && ch = Yes then memo else (None, snd memo) in
    let (a, _, memo) = type_check id.elt t a memo in
    Flow_data.end_def (id.elt, Flow.loc id.pos);
    let v = lazy (Live.eval t) in
    let close = if add_value id oc t a v then "close" else "open" in
    (* the values of the files given on the command line are printed *)
    if (nodep && not (Compile.is_root ())) || !Flow.check then
      begin
        try ignore (Lazy.force (find_value id.elt).value_eval) with Eval.C_function f ->
          wrn_msg "val %s is not evaluated: it calls %s, a function of C" id.elt f
      end;
    if Compile.is_root () then Compile.(roots := find_value id.elt :: !roots);
    if verbose then
      out "val %s %s : %a\n%!" close id.elt Print.ex a;
    begin
      match ch with
      | No -> raise (Unexpected_success id)
      | Maybe -> wrn_msg "definition at %a is accepted" print_wrn_pos id.pos
      | Yes -> ();
    end;
    (* out "  = %a\n%!" Print.ex (Erase.to_valu v); *)
    memo
  with
  | Sys.Break -> raise (Type_error(E(T,t), a, Sys.Break))
  | Type_error _ | Loops _ as e when not (is_break e) ->
     begin
       match ch with
       | No -> ()
       | Maybe -> wrn_msg "definition at %a is not accepted" print_wrn_pos id.pos
       | Yes -> raise e
     end;
     memo
  | Type_error _ as e -> raise e
  | e ->
     Printf.printf "Unexpected %s\n%!" (Printexc.to_string e); raise e
  end

and interpret : bool -> Memo.memo2 -> Raw.toplevel -> Memo.memo2 =
  fun nodep memo top ->
  let verbose = (!verbose > Quiet) && nodep in
  let open Env in
  match top with
  | Sort_def(id,s) ->
      let Ast.Sort s = unsugar_sort s in
      if verbose then
        out "sort %s ≔ %a\n%!" id.elt Print.sort s;
      add_sort id.elt s;
      memo
  | Expr_def(id,s,e) ->
      let Box(s,e) = unsugar_expr e s in
      let ee = Bindlib.unbox e in
      if verbose then
        out "expr %s : %a ≔ %a\n%!" id.elt Print.sort s Print.ex ee;
      add_expr id s e;
      memo
  | Valu_def(id,ch,oc,a,t) ->
      let a = unbox (to_prop (unsugar_expr a _sp)) in
      let t = unbox (to_term (unsugar_expr t _st)) in
      define nodep memo id ch oc a t
  | System_if(names,tops) ->
     List.iter add_test names;
     List.fold_left (interpret nodep) memo tops
  | Extern_type(header,id,c_type) ->
      let k = Prim.{ u64 with opaque = Some { name = id.elt; header; c_type } } in
      add_expr id Sorts.P (Ast.mach id.pos k);
      memo
  | Extern_def(header,id,a,code,is_call) ->
      let a = unbox (to_prop (unsugar_expr a _sp)) in
      let t = C_function.term id.pos header code is_call a in
      define nodep memo id Yes None a t
  | Clos_def(b, lids) ->
      let s = if b then "closing" else "opening" in
      let fn lid =
        if verbose then Printf.printf "%s %s\n%!" s lid.elt;
        try let d = SMap.find lid.elt !env.global_values in
            ignore (Timed.set (Timed.Time.save ()) d.value_clos b)
        with Not_found -> unbound_var lid
      in
      List.iter fn lids;
      memo
  | Include(fn) ->
      if verbose then
        out "include %S\n%!" fn;
      Log.without (handle_file false) fn;
      memo
  | Def_list(tops) ->
     List.fold_left (interpret nodep) memo tops
  | Glbl_set(l)    ->
      begin
        let open Ast in
        match l with
        | Alvl{t;c;verbose} ->
           Typing.default_auto_lvl.t <- t;
           Typing.default_auto_lvl.c <- c;
           Option.iter (fun v -> Typing.default_auto_lvl.v <- v) verbose
        | Verbose_auto v -> Typing.default_auto_lvl.v <- v
        | Logs s      -> Log.set_enabled s
        | Keep s      -> Equiv.keep_intermediate := s
      end;
      memo
  | Warning(s,top) ->
     let (memo, seen) = with_warning s.elt (fun () -> interpret nodep memo top) in
     if not seen then raise (Missing_warning s);
     memo
  | Infix(sym,infix) ->
     add_infix sym infix;
     memo

and load_infix : string -> unit = fun fn ->
  (try  Env.load_infix fn
   with Env.Compile ->
     compile_file false fn;
     try Env.load_infix fn
     with Env.Compile -> failwith "source changed during compilation")

and compile_file : bool -> string -> unit = fun nodep fn ->
  let show = !verbose > Silent in
  if show && Unix.isatty Unix.stdout then out "[%s]\r%!" fn;
  let start = Sys.time () and included = !compile_time in
  reset_constructors ();
  let flow = Flow_data.start (!Env.parents = []) in
  Env.start fn;
  let save = !Env.env in
  let save_log = Log.get_enabled () in
  let save_settings = get_settings () in
  set_settings (Lazy.force default_settings);
  Env.env := Env.empty;
  (* avoid timing of grammar compilation *)
  let _ = Grammar.compile entry in
  let ast = Chrono.add_time parsing_chrono parse_file fn in
  let memo_file = Filename.remove_extension fn ^ ".mem" in
  let memo = Memo.load_memo memo_file in
  let (_,memo) = List.fold_left (interpret nodep) (Some memo, []) ast in
  Typing.flow_apply_csts ();
  Live.check (Flow_data.(all (fun d -> d.edges)));
  Memo.save_memo memo_file (List.rev memo);
  if Compile.is_root () then Compile.compile (Flow_data.(all (fun d -> d.edges)))
  else Env.save_file fn;
  Flow_data.finish fn flow;
  Env.env := save;
  Log.set_enabled save_log;
  set_settings save_settings;
  (* without the time of the included files *)
  let time = Sys.time () -. start -. (!compile_time -. included) in
  compile_time := !compile_time +. time;
  if show then out "[%s] %.1fs\n%!" fn time

(* Handling the files. *)
and handle_file : bool -> string -> unit = fun nodep fn ->
  try
    if !Compile.output <> None && nodep then compile_file nodep fn else
    try
      if !recompile && nodep then raise Env.Compile;
      Env.load_file fn
    with Env.Compile ->
        begin
          compile_file nodep fn;
          try Env.load_file fn
          with Env.Compile ->
            failwith "source changed during compilation"
        end
  with
  | Pos.Parse_error(b,p,msg)             ->
     let p = Pos.mk_pos (Input.byte_pos b p)
               (Input.byte_pos b p) (Input.infos b)
     in
     err_msg "%a" print_err_pos p;
     err_msg "No parse.";
     exit 1
  | Unbound_sort(s, p) ->
     if has_pos p then err_msg "%a" print_err_pos p;
     err_msg "Unbound sort %s." s;
     exit 1
  | Sort_clash(t,s)         ->
     if has_pos t.pos then err_msg "%a" print_err_pos t.pos;
     err_msg "Sort %a expected for %a."
       pretty_print_raw_sort s print_raw_expr t;
     exit 1
  | Too_many_args(e)        ->
     if has_pos e.pos then
       err_msg "%a" print_err_pos e.pos;
     err_msg "Expr %a has too many arguments." print_raw_expr e;
     exit 1
  | Unbound_variable(x)   ->
     if has_pos x.pos then err_msg "%a" print_err_pos x.pos;
     err_msg "Unbound variable %s." x.elt;
     exit 1
  | Patterns.Mixed_patterns(c) ->
     err_msg "The constructor %s and a record are in the same place at %a." c.elt print_err_pos c.pos;
     exit 1
  | Patterns.Unused_pattern(p) ->
     err_msg "This line is never chosen: the ones before accept everything.";
     err_msg "  %a" print_err_pos p;
     exit 1
  | Patterns.Missing_numbers(p) ->
     err_msg "There is no line for the other numbers: add one with a variable, or with _.";
     err_msg "  %a" print_err_pos p;
     exit 1
  | Env.Unknown_constructors(l) ->
     err_msg "The other constructors are not known, or several types have the constructors %s." (String.concat ", " l);
     err_msg "Write all of them in the patterns.";
     exit 1
  | Env.Unknown_fields(l) ->
     err_msg "The other fields are not known: no type, or several ones, have the fields %s." (String.concat ", " l);
     err_msg "Write { (x : t) with … }, where t is the name of the type.";
     exit 1
  | Too_many_elements(p)    ->
     err_msg "The type of the indexes of this array is too small.";
     err_msg "  %a" print_err_pos p;
     exit 1
  | Already_matched(c)      ->
     if has_pos c.pos then err_msg "%a" print_err_pos c.pos;
     err_msg "Variant %s has already been matched." c.elt;
     exit 1

(** Main parsing function taking as input a file name. *)
and parse_file : string -> toplevel list = fun fn ->
  let blank = Regexp.blank_regexp "\\(\\(//[^\n]*\\)\\|[ \t\n\r]*\\)*" in
  let parse f =
    Grammar.parse_file ~utf8:Utf8.UTF8 entry blank f
  in
  List.map (fun act -> act ()) (parse fn)
