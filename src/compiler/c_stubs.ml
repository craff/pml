(** The code in C for the functions of C that a program uses. All the numbers are given in 64 bits,
    as in {!Prim.wrap}: a small function converts them. It is inlined in the program. *)

open Prim

let name e = Printf.sprintf "pml_c_%x" (Hashtbl.hash_param 100 100 e)

let c_type k = match k.opaque with Some o -> o.c_type | None -> if k.float then (if k.bits = 64 then "double" else "float") else
  Printf.sprintf "%sint%d_t" (if k.signed then "" else "u") k.bits

let headers es =
  let of_type k = Option.map (fun (o : opaque) -> o.header) k.opaque in
  let fn (e : extern) = e.header :: List.filter_map of_type (Option.to_list e.res @ e.args) in
  let hs = List.sort_uniq compare (List.concat_map fn es) in
  "#include <stdint.h>\n" ^ String.concat "" (List.map (Printf.sprintf "#include \"%s\"\n") hs)

let numbered l = List.mapi (fun i k -> (Printf.sprintf "x%d" i, k)) l

let code es =
  let bits k = Printf.sprintf "union { uint%d_t n; %s x; }" k.bits (c_type k) in
  let arg (x,k) =
    if k.float || k.opaque <> None then Printf.sprintf "((%s){ .n = %s }).x" (bits k) x
    else Printf.sprintf "(%s)%s" (c_type k) x in
  let stub e =
    let args = numbered e.args in
    let call = if e.is_call then
        Printf.sprintf "%s(%s)" e.code (String.concat ", " (List.map arg args))
      else e.code in
    let body = match e.res with
      | None                 -> call ^ "; return 0;"
      | Some k when k.float  ->
         (* there is only one [nan] *)
         Printf.sprintf "%s r = %s; return r != r ? 0x%LXu : ((%s){ .x = r }).n;" (c_type k) call
           (of_float k nan) (bits k)
      | Some { opaque = Some o; _ } ->
         Printf.sprintf "union { uint64_t n; %s x; } r = { .n = 0 }; r.x = %s; return r.n;" o.c_type call
      | Some k               ->
         Printf.sprintf "%s r = %s; return %sr;" (c_type k) call (if k.signed then "(int64_t)" else "") in
    let params = if args = [] then "void" else
      String.concat ", " (List.map (fun (x,_) -> "uint64_t " ^ x) args) in
    Printf.sprintf "API uint64_t %s(%s) { %s }\n" (name e) params body
  in
  headers es ^ "#ifdef _WIN32\n#define API __attribute__((sysv_abi))\n#else\n#define API\n#endif\n"
  ^ String.concat "" (List.map stub es)

(** A file in C++, which is only checked: its templates know the types of a function. *)
let check es =
  let kind k = match k.opaque with
    | Some o -> Printf.sprintf "opaque<%s>" o.c_type
    | None   -> Printf.sprintf "number<%d, %b, %b>" k.bits k.signed k.float in
  let test e =
    let res = match e.res with Some k -> kind k | None -> "nothing" in
    if e.is_call then
      Printf.sprintf "constexpr bool t_%s = function<%s>::check(&%s);\n" (name e)
        (String.concat ", " (res :: List.map kind e.args)) e.code
    else
      Printf.sprintf "constexpr bool t_%s = same<%s, decltype(value(%s))>();\n" (name e) res e.code
  in
  headers es ^ {|
template<int bits, bool is_signed, bool is_float> struct number { };
template<class T> struct opaque { };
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
template<class C> struct agree<nothing, C> {
  static_assert(__is_void(C), "this function of C has a result");
};
template<class P, class C> constexpr bool same() { return sizeof(agree<P, C>) > 0; }
template<class T> T value(T x);
constexpr bool all() { return true; }
template<class... T> constexpr bool all(bool, T... l) { return all(l...); }
template<class R, class... A> struct function {
  template<class S, class... B> static constexpr bool check(S (*)(B...)) {
    static_assert(sizeof...(A) == sizeof...(B), "not the same number of arguments in PML and in C");
    return same<R, S>() && all(same<A, B>()...);
  }
};
|} ^ String.concat "" (List.map test es)
