(** The code in C for the functions of C that a program uses. All the numbers are given in 64 bits,
    as in {!Prim.wrap}: a small function converts them. It is not inlined: the calls to C must not have an
    entry in the tables of the GC. *)

open Prim

let name e = Printf.sprintf "pml_c_%x" (Hashtbl.hash_param 100 100 e)

let c_type k = match k.opaque with Some o -> o.c_type | None -> if k.float then (if k.bits = 64 then "double" else "float") else
  Printf.sprintf "%sint%d_t" (if k.signed then "" else "u") k.bits

let headers es =
  let of_type k = Option.map (fun (o : opaque) -> o.header) k.opaque in
  let kind = function Number k | Table (k,_) -> k in
  let fn (e : extern) = e.header :: List.filter_map of_type (Option.to_list e.res @ List.map kind e.args) in
  (* the order of the headers of a function matters on Windows *)
  let add hs h = if List.mem h hs then hs else h :: hs in
  let hs = List.rev (List.fold_left add [] (List.concat_map (String.split_on_char ' ')
                                              (List.concat_map fn es))) in
  "#include <stdint.h>\n" ^ String.concat "" (List.map (Printf.sprintf "#include \"%s\"\n") hs)

let numbered l = List.mapi (fun i k -> (Printf.sprintf "x%d" i, k)) l

(** The arguments of an expression, as they are declared in C. *)
let typed e =
  let fn name a = match a with
    | Number k     -> Printf.sprintf "%s %s" (c_type k) name
    | Table (k, w) ->
       let ty = if k.bits = 8 && not k.signed then "char" else c_type k in
       Printf.sprintf "%s%s *%s" (if w then "" else "const ") ty name in
  if e.names = [] then [] else List.map2 fn e.names e.args

let code es =
  let bits k = Printf.sprintf "union { uint%d_t n; %s x; }" k.bits (c_type k) in
  let arg (x,a) = match a with
    | Table _  -> x
    | Number k ->
    if k.float || k.opaque <> None then Printf.sprintf "((%s){ .n = %s }).x" (bits k) x
    else Printf.sprintf "(%s)%s" (c_type k) x in
  let stub e =
    let args = numbered e.args in
    let call = if e.is_call then
        Printf.sprintf "%s(%s)" e.code (String.concat ", " (List.map arg args))
      else e.code in
    let locals = String.concat "" (List.map2 (fun d x -> Printf.sprintf "%s = %s; " d (arg x)) (typed e)
                                     (if e.names = [] then [] else args)) in
    let (call, result) = match e.res with
      | None                 -> (call, "0")
      | Some k when k.float  ->
         (* there is only one [nan] *)
         (Printf.sprintf "%s r = %s" (c_type k) call,
          Printf.sprintf "r != r ? 0x%LXu : ((%s){ .x = r }).n" (of_float k nan) (bits k))
      | Some { opaque = Some o; _ } ->
         (Printf.sprintf "union { uint64_t n; %s x; } r = { .n = 0 }; r.x = %s" o.c_type call, "r.n")
      | Some k               ->
         (Printf.sprintf "%s r = %s" (c_type k) call, if k.signed then "(int64_t)r" else "r") in
    (* clang does not know that the program writes and reads the arrays: this forbids to move
       these accesses *)
    let is_table = function Table _ -> true | Number _ -> false in
    let fence = if List.exists is_table e.args then "__asm__ volatile(\"\" : : : \"memory\"); " else "" in
    let params = if args = [] then "void" else
      String.concat ", " (List.map (fun (x,a) ->
        (match a with Number _ -> "uint64_t " | Table _ -> "void *") ^ x) args) in
    Printf.sprintf "__attribute__((noinline)) API uint64_t %s(%s) { %s%s%s; %sreturn %s; }\n" (name e) params locals fence call fence result
  in
  headers es ^ "#ifdef _WIN32\n#define API __attribute__((sysv_abi))\n#else\n#define API\n#endif\n"
  ^ String.concat "" (List.map stub es)

(** A file in C++, which is only checked: its templates know the types of a function. *)
let check es =
  let kind k = match k.opaque with
    | Some o -> Printf.sprintf "opaque<%s>" o.c_type
    | None   -> Printf.sprintf "number<%d, %b, %b>" k.bits k.signed k.float in
  let arg = function
    | Number k     -> kind k
    | Table (k, w) -> Printf.sprintf "%s<%s>" (if w then "written" else "table") (kind k) in
  let test e =
    let res = match e.res with Some k -> kind k | None -> "nothing" in
    if e.is_call then
      Printf.sprintf "constexpr bool t_%s = function<%s>::check(&%s);\n" (name e)
        (String.concat ", " (res :: List.map arg e.args)) e.code
    else
      let f = name e in
      Printf.sprintf "inline auto f_%s(%s) { %s%s; }\nconstexpr bool t_%s = same_result<%s>(&f_%s);\n"
        f (String.concat ", " (typed e)) (if e.res = None then "" else "return ") e.code f res f
  in
  headers es ^ {|
template<int bits, bool is_signed, bool is_float> struct number { };
template<class T> struct opaque { };
template<class T> struct table { };
template<class T> struct written { };
struct nothing { };
template<class P, class C> struct agree;
template<int bits, bool is_signed, bool is_float, class C>
struct agree<number<bits, is_signed, is_float>, C> {
  static_assert(__is_arithmetic(C) || __is_enum(C), "a number in PML, but not in C");
  static_assert(sizeof(C) * 8 == bits, "not the same number of bits in PML and in C");
  static_assert(__is_floating_point(C) == is_float, "a floating point number and an integer");
  static_assert(is_float || __is_enum(C) || (C(-1) < C(0)) == is_signed, "signed or unsigned: not the same in PML and in C");
};
template<class T, class C> struct agree<opaque<T>, C> {
  static_assert(__is_same(T, C), "not the same type in PML and in C");
  static_assert(sizeof(T) <= 8, "this type is too large");
};
// [void] and [char] are used for the arrays of bytes
template<class K, class C> struct element : agree<K, C> { };
template<bool s> struct element<number<8, s, false>, char> { };
template<class K> struct element<K, void> { };
template<class K, class C> struct agree<table<K>, C> {
  static_assert(sizeof(C) == 0, "an array in PML, but not in C, or C may change it: it must then be in the result");
};
template<class K, class C> struct agree<table<K>, const C *> : element<K, C> { };
template<class K, class C> struct agree<written<K>, C> {
  static_assert(sizeof(C) == 0, "an array which is changed in PML, but not in C");
};
template<class K, class C> struct agree<written<K>, const C *> {
  static_assert(sizeof(C) == 0, "C does not change this array: it must not be in the result");
};
template<class K, class C> struct agree<written<K>, C *> : element<K, C> { };
template<class C> struct agree<nothing, C> {
  static_assert(__is_void(C), "this function of C has a result");
};
template<class P, class C> constexpr bool same() { return sizeof(agree<P, C>) > 0; }
template<class R, class S, class... B> constexpr bool same_result(S (*)(B...)) { return same<R, S>(); }
constexpr bool all() { return true; }
template<class... T> constexpr bool all(bool, T... l) { return all(l...); }
template<class R, class... A> struct function {
  template<class S, class... B> static constexpr bool check(S (*)(B...)) {
    static_assert(sizeof...(A) == sizeof...(B), "not the same number of arguments in PML and in C");
    return same<R, S>() && all(same<A, B>()...);
  }
};
|} ^ String.concat "" (List.map test es)
