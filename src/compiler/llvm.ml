(** Production of LLVM from the low level code. *)

open Extra
open Ir
open Code

module M = Layout.M

(** Values are pointers in the address space 1: LLVM knows that the GC may change
    them during a call. A function that may allocate has the allocation pointer as first
    argument, and gives it back with its result. *)
let gc = "ptr addrspace(1)"

(** What comes before the program: the functions with a frame that the GC must read, or
    that are called by the C code. *)
let prelude = {llvm|
attributes #0 = { nounwind }
!0 = !{!"branch_weights", i32 1, i32 1000000} ; for the calls of the GC
!1 = !{!"branch_weights", i32 16, i32 1}
!2 = !{!"branch_weights", i32 1, i32 16}
!3 = !{!"branch_weights", i32 1000000, i32 1}
; the bounds of the arrays and the headers are never in the same place as the elements
!4 = !{!"pml"}
!5 = !{!"header", !4}
!6 = !{!"element", !4}
!7 = !{!5, !5, i64 0}
!8 = !{!6, !6, i64 0}
attributes #1 = { nounwind "gc-leaf-function" }
declare ptr @llvm.frameaddress.p0(i32)
declare ptr @pml_collect(ptr, i64)
declare i32 @pml_full(ptr, i64)
declare void @pml_print(ptr)
declare ptr @pml_tick(ptr, ptr)
declare void @pml_abort(ptr)
declare i64 @pml_array_size(i64, i64, i64)
declare i64 @pml_minor_size(i64)
declare ptr @pml_new_array(ptr, i64, i64, i64, i64)
declare i64 @pml_repr(ptr)
declare i64 @pml_index(ptr)
declare ptr @pml_index_mark(ptr)
declare void @pml_check_array(ptr, i64)
declare { ptr, i64 } @pml_get(ptr, i64)
declare void @pml_put_value(ptr, i64, ptr)
declare void @pml_put_raw(ptr, i64, i64, i64, i64)
declare void @pml_put_all(ptr, i64, ptr, i64)
declare void @pml_put(ptr, i64, ptr, i64)
declare void @pml_fill(ptr, i64, i64, i64, i64)
declare i64 @pml_copy_size(ptr)
declare ptr @pml_copy(ptr, ptr)
declare ptr @pml_whole(ptr, i64, i64, i64, i64)
declare ptr @pml_join(ptr, ptr, i64, i64, i64, i64, i64)
declare i64 @pml_fit_size(ptr, ptr)
declare void @pml_fit(ptr, ptr, ptr, i64)
declare ptr @pml_fit_array()
declare ptr @pml_fit_element()
declare void @pml_restore(ptr, ptr, ptr)
declare i32 @pml_is_done(ptr)
declare ptr @pml_result(ptr)
declare void @pml_start_lazy(ptr)
declare void @pml_set_lazy(ptr, ptr)
declare void @pml_spawn(ptr)
declare zeroext i1 @pml_young(ptr)
declare ptr @pml_last(ptr)
declare void @pml_write(ptr, i64, ptr)
declare preserve_mostcc void @pml_plug(ptr, i64, ptr)
declare zeroext i1 @pml_own(ptr)
declare i32 @pml_take_task(ptr)
declare ptr @pml_global(ptr)
declare void @pml_add_static(ptr)
declare ptr @pml_arg(i64)
declare ptr @pml_enter(ptr)
declare void @pml_leave(ptr)
declare void @pml_set_root(ptr)
declare ptr @pml_get_root()
declare { ptr, ptr } @pml_capture(ptr)
declare { ptr, ptr } @pml_mark(ptr)
declare ptr @pml_restored()
declare { ptr, ptr } @pml_wait(ptr)
declare { ptr, i64 } @pml_call_c(ptr, ptr, i64, i64, i64, i64)

; The GC only updates the values in the address space 1, which are not in a structure.
; The conversions use an empty assembly instruction, that LLVM cannot move after a call,
; nor remove when the same one was done before a call. The results of functions leave the
; structures in [prepare_gc].
define internal ptr @raw(ptr addrspace(1) %v) alwaysinline #1 {
  %r = call ptr asm sideeffect "", "=r,0"(ptr addrspace(1) %v) #1
  ret ptr %r
}
define internal ptr addrspace(1) @val(ptr %p) alwaysinline #1 {
  %v = call ptr addrspace(1) asm sideeffect "", "=r,0"(ptr %p) #1
  ret ptr addrspace(1) %v
}

define internal { ptr, ptr addrspace(1) } @pml_delim(ptr %hp, ptr addrspace(1) %env, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), double, double, double, double, double, double, double, double) noinline #0 gc "statepoint-example" {
  %f = load ptr, ptr addrspace(1) %env
  %here = call ptr @llvm.frameaddress.p0(i32 0)
  %old = call ptr @pml_enter(ptr %here) #1
  %r = call { ptr, ptr addrspace(1) } %f(ptr %hp, ptr addrspace(1) null, ptr addrspace(1) %env, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef, double undef, double undef, double undef, double undef, double undef, double undef, double undef, double undef)
  call void @pml_leave(ptr %old) #1
  ret { ptr, ptr addrspace(1) } %r
}

; [pml_capture] returns once with the continuation, and then without it each time it is
; used. The closure is not in the frame, because the continuation would keep it.
define internal { ptr, ptr addrspace(1) } @pml_save(ptr %hp, ptr addrspace(1) %env, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), double, double, double, double, double, double, double, double) noinline #0 gc "statepoint-example" {
  %e = call ptr @raw(ptr addrspace(1) %env) #1
  call void @pml_set_root(ptr %e) #1
  %c = call { ptr, ptr } @pml_capture(ptr %hp)
  %hp1 = extractvalue { ptr, ptr } %c, 0
  %k = extractvalue { ptr, ptr } %c, 1
  %again = icmp eq ptr %k, null
  br i1 %again, label %resume, label %first
first:
  %e1 = call ptr @pml_get_root() #1
  %env1 = call ptr addrspace(1) @val(ptr %e1) #1
  %k1 = call ptr addrspace(1) @val(ptr %k) #1
  %f = load ptr, ptr addrspace(1) %env1
  %r = musttail call { ptr, ptr addrspace(1) } %f(ptr %hp1, ptr addrspace(1) %k1, ptr addrspace(1) %env1, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef, double undef, double undef, double undef, double undef, double undef, double undef, double undef, double undef)
  ret { ptr, ptr addrspace(1) } %r
resume:
  %v = call ptr @pml_restored() #1
  %v1 = call ptr addrspace(1) @val(ptr %v) #1
  %r0 = insertvalue { ptr, ptr addrspace(1) } undef, ptr %hp1, 0
  %r1 = insertvalue { ptr, ptr addrspace(1) } %r0, ptr addrspace(1) %v1, 1
  ret { ptr, ptr addrspace(1) } %r1
}

; The same if the continuation is not used after the end of [save]: this frame stays during the whole call.
define internal { ptr, ptr addrspace(1) } @pml_save_here(ptr %hp, ptr addrspace(1) %env, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), double, double, double, double, double, double, double, double) noinline #0 gc "statepoint-example" {
  %e = call ptr @raw(ptr addrspace(1) %env) #1
  call void @pml_set_root(ptr %e) #1
  %c = call { ptr, ptr } @pml_mark(ptr %hp)
  %hp1 = extractvalue { ptr, ptr } %c, 0
  %k = extractvalue { ptr, ptr } %c, 1
  %again = icmp eq ptr %k, null
  br i1 %again, label %resume, label %first
first:
  %e1 = call ptr @pml_get_root() #1
  %env1 = call ptr addrspace(1) @val(ptr %e1) #1
  %k1 = call ptr addrspace(1) @val(ptr %k) #1
  %f = load ptr, ptr addrspace(1) %env1
  %r = call { ptr, ptr addrspace(1) } %f(ptr %hp1, ptr addrspace(1) %k1, ptr addrspace(1) %env1, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef, double undef, double undef, double undef, double undef, double undef, double undef, double undef, double undef)
  ret { ptr, ptr addrspace(1) } %r
resume:
  %v = call ptr @pml_restored() #1
  %v1 = call ptr addrspace(1) @val(ptr %v) #1
  %r0 = insertvalue { ptr, ptr addrspace(1) } undef, ptr %hp1, 0
  %r1 = insertvalue { ptr, ptr addrspace(1) } %r0, ptr addrspace(1) %v1, 1
  ret { ptr, ptr addrspace(1) } %r1
}

define internal { ptr, ptr addrspace(1) } @pml_wait_task(ptr %hp, ptr addrspace(1) %v, ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), ptr addrspace(1), double, double, double, double, double, double, double, double) noinline #0 gc "statepoint-example" {
  %e = call ptr @raw(ptr addrspace(1) %v) #1
  call void @pml_set_root(ptr %e) #1
  %c = call { ptr, ptr } @pml_wait(ptr %hp)
  %hp1 = extractvalue { ptr, ptr } %c, 0
  %r = extractvalue { ptr, ptr } %c, 1
  %r1 = call ptr addrspace(1) @val(ptr %r) #1
  %r2 = insertvalue { ptr, ptr addrspace(1) } undef, ptr %hp1, 0
  %r3 = insertvalue { ptr, ptr addrspace(1) } %r2, ptr addrspace(1) %r1, 1
  ret { ptr, ptr addrspace(1) } %r3
}

; A task, computed by another thread.
define ptr @pml_run(ptr %hp, ptr %f, ptr %v) noinline #0 gc "statepoint-example" {
  %v1 = call ptr addrspace(1) @val(ptr %v) #1
  %r = call { ptr, ptr addrspace(1) } %f(ptr %hp, ptr addrspace(1) null, ptr addrspace(1) %v1, ptr addrspace(1) undef, ptr addrspace(1) undef, ptr addrspace(1) undef, double undef, double undef, double undef, double undef, double undef, double undef, double undef, double undef)
  %hp1 = extractvalue { ptr, ptr addrspace(1) } %r, 0
  ret ptr %hp1
}
|llvm}

(** All the functions have the same number of parameters, which are in registers: this is
    what LLVM needs for [musttail]. The other arguments are written in an array, and read
    at the beginning of the function. *)
let in_registers = 5

(** The raw integers are in the registers of floating point numbers, that are always free.
    The other ones are in blocks. *)
let raw_registers = 8

(** Kind for each argument: there are not enough registers for all the raw integers. *)
let limit_raws : Repr.kind list -> Repr.kind list = fun l ->
  let fn (nb, l) k =
    if k = Repr.Word || nb = raw_registers then (nb, Repr.Word :: l) else (nb + 1, k :: l) in
  List.rev (snd (List.fold_left fn (0, []) l))

let with_raws l raws =
  l @ raws @ List.init (raw_registers - List.length raws) (fun _ -> "double undef")

let split_args l =
  assert (List.length l <= 1024);          (* MAX_ARGS in runtime.c *)
  let l = List.mapi (fun i x -> (i - in_registers, x)) l in
  let (l1, l2) = List.partition (fun (i,_) -> i < 0) l in
  (List.map snd l1, l2)

let arg_slot b i =
  let x = Printf.sprintf "%%a.%d" (new_id ()) in
  Printf.bprintf b "  %s = call ptr @pml_arg(i64 %d) #1\n" x i; x

(** Print what is before a call, and return the arguments with their types. *)
let pass_args b values =
  let (l1, l2) = split_args values in
  let fn (i,v) = Printf.bprintf b "  store %s %s, ptr %s\n" gc v (arg_slot b i) in
  List.iter fn l2;
  let missing = List.init (in_registers - List.length l1) (fun _ -> "undef") in
  List.map (fun v -> gc ^ " " ^ v) (l1 @ missing)

(** The parameters with their types. The function prints the beginning of the body. *)
let get_args b names raws =
  let (l1, l2) = split_args names in
  let fn (i,x) =
    let p = arg_slot b i in
    Printf.bprintf b "  %%%s = load %s, ptr %s\n" x gc p
  in
  let missing = List.init (in_registers - List.length l1) (fun _ -> "") in
  let l1 = List.map (fun x -> " %" ^ x) l1 @ missing in
  let real x = Printf.bprintf b "  %%%s = bitcast double %%%s.d to i64\n" x x in
  let missing = List.init (raw_registers - List.length raws) (fun _ -> "double") in
  (List.map (fun x -> gc ^ x) l1 @ List.map (Printf.sprintf "double %%%s.d") raws @ missing,
   fun () -> List.iter fn l2; List.iter real raws)

(** The registers of the result of a function, or of a call. *)
let result_registers kind pieces = match pieces with
  | Some p -> registers p
  | None   -> List.map (fun raw -> if raw then Integer else Address) (parts kind)

(** Type of the result of a function, with the allocation pointer ? *)
let result_type ?pieces hp kind =
  let l = List.map (fun r -> if r = Address then gc else "double") (result_registers kind pieces) in
  match if hp then "ptr" :: l else l with
  | [ty] -> ty
  | l    -> Printf.sprintf "{ %s }" (String.concat ", " l)

type join =
  { label        : string
  ; raws_join    : bool list
  ; mutable from : (string list * string * string) list }

(** Flag of the blocks that only contain a machine integer without constructor. *)
let boxed_flag = 64

(** Header of a block, see [runtime.c]. *)
let word (values, raws) kind =
  let (k, index) = match kind with
    | Values i      -> (0, i)
    | Number        -> (boxed_flag, 0)
    | Closure_block -> (8, 0)
    | Static        -> (24, 0)
    | Lazy_block    -> (32, 0)
  in
  if values > 1023 || raws > 63 then
    (Output.err_msg "A block with too many fields is needed."; exit 1);
  (index lsl 32) lor (raws lsl 18) lor (values lsl 8) lor k lor 1

(** Word of a block that the compiler writes. *)
type static_word = Const of const | Int of int64

(** Header and words of such a block, from its size, its index and its fields: this is the
    same as [Alloc], and then [Fill], [Pack], etc. *)
let static_block : int * int -> int -> (Repr.position * const) list -> int64 * static_word list =
  fun (n, m) index fields ->
    let header = ref (Int64.of_int (word (n,m) (Values index) lor word (0,0) Static)) in
    let words = Array.init (n + m) (fun i -> if i < n then Const CUnit else Int 0L) in
    let add_bits i n = header := Int64.(logor !header (shift_left n i)) in
    let number c = match c with CNum(_,n) -> n | CUnit -> 0L | _ -> assert false in
    let atom c = match c with CAtom n -> Int64.of_int n | CUnit -> 0L | _ -> assert false in
    let packed = ref [] in
    let add (p, c) = match (p : Repr.position) with
      | At_value i     -> words.(i) <- Const c
      | At_raw i       -> words.(i) <- Int (number c)
      | At_small(i,s)  ->
         let n = match s with Repr.Number _ -> number c | Atoms _ -> atom c in
         add_bits (32 + i) Int64.(logand n (sub (shift_left 1L (Repr.bits s)) 1L))
      | At_mixed(i,b,t) ->
         (match c with
          | CNum(k,n) ->
             words.(i) <- Int n;
             (match t with Always _ -> () | In_header b -> add_bits (32 + b) (Int64.of_int (Repr.code k)))
          | _         -> words.(i) <- Const c; add_bits (24 + b) 1L)
      | At_packed p    -> packed := (p, c) :: !packed
    in
    List.iter add fields;
    let pack nb ((f : Repr.packed), c) =
      let add_code q code = add_bits (32 + f.bit) Int64.(logor (shift_left q 4) (of_int code)) in
      match c with
      | CNum(k,n) when k.bits <= f.room ->
         add_code Int64.(logand n (sub (shift_left 1L f.room) 1L)) (Repr.code k lor 8); nb
      | CNum(k,n)                       ->
         add_code 0L (Repr.code k - 1); words.(f.nb + nb) <- Int n; nb + 1
      | CAtom n when n < 1 lsl f.room   -> add_code (Int64.of_int n) 15; nb
      | _                               ->
         add_bits (24 + nb) 1L; words.(f.nb + nb) <- Const c; nb + 1
    in
    let packed = List.sort (fun ((p : Repr.packed),_) ((q : Repr.packed),_) ->
      compare p.rank q.rank) !packed in
    let nb = List.fold_left pack 0 packed in
    (* the unused words of these fields are removed, but a block is never empty *)
    let free = List.length packed - (if n = 0 && packed <> [] then max nb 1 else nb) in
    (Int64.sub !header (Int64.of_int (free lsl 18))
    , Array.to_list (Array.sub words 0 (n + m - free)))

(** Constants, except the global variables. *)
let llvm_const c = match c with
  | CUnit      -> "null"
  | CAtom n    -> Printf.sprintf "inttoptr (i64 %d to %s)" (2 * n + 1) gc
  | CClos f    ->
     Printf.sprintf "addrspacecast (ptr getelementptr (i8, ptr @%s_clos, i64 8) to %s)" f gc
  | CCode f    -> Printf.sprintf "addrspacecast (ptr @%s to %s)" f gc
  | CNum(k,n)  ->
     Printf.sprintf "addrspacecast (ptr getelementptr (i8, ptr @num.%d.%Lu, i64 8) to %s)" (Repr.code k) n gc
  | CData id   ->
     Printf.sprintf "addrspacecast (ptr getelementptr (i8, ptr @data.%d, i64 8) to %s)" id gc
  | CMark k    -> Printf.sprintf "inttoptr (i64 %d to %s)" (- 2 * Repr.code k - 3) gc
  | CGlob _    -> assert false

(** The same as {!llvm_prim} when the arguments or the result are floating point numbers. *)
let llvm_float set (k : Prim.kind) (o : Prim.op) args =
  let set fmt = Printf.ksprintf set fmt in
  let ty (k : Prim.kind) =
    if not k.float then Printf.sprintf "i%d" k.bits
    else if k.bits = 64 then "double" else "float" in
  let of_bits (k : Prim.kind) v =
    let v = if k.bits = 64 then v else set "trunc i64 %s to i%d" v k.bits in
    if k.float then set "bitcast i%d %s to %s" k.bits v (ty k) else v
  in
  let to_bits (k : Prim.kind) v =
    let v = if k.float then set "bitcast %s %s to i%d" (ty k) v k.bits else v in
    if k.bits = 64 then v else
      set "%s i%d %s to i64" (if k.signed then "sext" else "zext") k.bits v
  in
  let t = ty k in
  let name = Printf.sprintf "f%d" k.bits in
  let sign (k : Prim.kind) = if k.signed then "s" else "u" in
  let two s x y = set "%s %s %s, %s" s t x y in
  match (o, List.map (of_bits k) args) with
  | (Add , [x;y])   -> to_bits k (two "fadd" x y)
  | (Sub , [x;y])   -> to_bits k (two "fsub" x y)
  | (Mul , [x;y])   -> to_bits k (two "fmul" x y)
  | (Div , [x;y])   -> to_bits k (two "fdiv" x y)
  | (Lt  , [x;y])   -> two "fcmp olt" x y
  | (Leq , [x;y])   -> two "fcmp ole" x y
  | (Eq  , [x;y])   -> two "fcmp oeq" x y
  | (Sqrt, [x])     -> to_bits k (set "call %s @llvm.sqrt.%s(%s %s)" t name t x)
  | (Fma , [x;y;z]) ->
     to_bits k (set "call %s @llvm.fma.%s(%s %s, %s %s, %s %s)" t name t x t y t z)
  | (Bits, [x]) when k.float ->
     let c = set "fcmp uno %s %s, %s" t x x in
     set "select i1 %s, i64 %Ld, i64 %s" c (Prim.of_float k nan) (to_bits k x)
  | (Bits, [x])     -> to_bits k x
  | (Cast k', [x])  ->
     let conv s = to_bits k' (set "%s %s %s to %s" s t x (ty k')) in
     if not k.float then conv (sign k ^ "itofp")
     else if k'.float then conv (if k'.bits > k.bits then "fpext" else "fptrunc")
     else to_bits k' (set "call %s @llvm.fpto%si.sat.%s.%s(%s %s)" (ty k') (sign k') (ty k')
                        name t x)
  | _               -> assert false

(** The functions of LLVM which are used here. *)
let float_functions =
  let two l f = List.concat_map f l in
  let fs = [("f32", "float"); ("f64", "double")] in
  String.concat "" (two fs (fun (f,t) ->
    Printf.sprintf "declare %s @llvm.sqrt.%s(%s)\ndeclare %s @llvm.fma.%s(%s, %s, %s)\n"
      t f t t f t t t
    :: two ["s"; "u"] (fun s -> List.map (fun n ->
         Printf.sprintf "declare i%d @llvm.fpto%si.sat.i%d.%s(%s)\n" n s n f t)
         [8; 16; 32; 64])))

(** Print an operation with [set], which gives the name of the result. The numbers are in
    64 bits, like in {!Prim.wrap}. *)
let llvm_prim set (k : Prim.kind) (o : Prim.op) args =
  let float = k.float || o = Bits || (match o with Cast k -> k.float | _ -> false) in
  if float then llvm_float set k o args else
  let wrap (k : Prim.kind) v =
    if k.bits = 64 then v else
      set (Printf.sprintf "%s i%d %s to i64" (if k.signed then "sext" else "zext") k.bits
             (set (Printf.sprintf "trunc i64 %s to i%d" v k.bits)))
  in
  let two s x y = set (Printf.sprintf "%s i64 %s, %s" s x y) in
  let choose c x y = set (Printf.sprintf "select i1 %s, i64 %s, i64 %s" c x y) in
  let signed s = (if k.signed then "s" else "u") ^ s in
  match (o, args) with
  | (Add   , [x;y]) -> wrap k (two "add" x y)
  | (Sub   , [x;y]) -> wrap k (two "sub" x y)
  | (Mul   , [x;y]) -> wrap k (two "mul" x y)
  | ((Div | Rem), [x;y]) when k.signed && k.bits = 64 ->
     (* the smallest number divided by -1 is an error for the processor *)
     let c = two "icmp eq" y "-1" in
     let z = choose c "1" y in
     if o = Rem then two "srem" x z else choose c (two "sub" "0" x) (two "sdiv" x z)
  | (Div   , [x;y]) -> wrap k (two (signed "div") x y)
  | (Rem   , [x;y]) -> two (signed "rem") x y
  | (And   , [x;y]) -> two "and" x y
  | (Or    , [x;y]) -> two "or" x y
  | (Xor   , [x;y]) -> two "xor" x y
  | ((Shl | Shr), [x;y]) ->
     (* LLVM gives no result if the shift is too large *)
     let c = two "icmp ugt" y "63" in
     let z = choose c "63" y in
     if o = Shr && k.signed then two "ashr" x z else
       choose c "0" (wrap k (two (if o = Shl then "shl" else "lshr") x z))
  | (Lt    , [x;y]) -> two ("icmp " ^ signed "lt") x y
  | (Leq   , [x;y]) -> two ("icmp " ^ signed "le") x y
  | (Eq    , [x;y]) -> two "icmp eq" x y
  | (Cast k, [x])   -> wrap k x
  | _               -> assert false

(** Option of the compilers. *)
let level = ref "-O2"

(** Number of recursive calls which are not tail calls, and number of instructions. *)
let rec recursive_calls : string -> code -> int * int = fun f c ->
  let sum l = List.fold_left (fun (a,b) (c,d) -> (a + c, b + d)) (0, 1) l in
  match c with
  | Seq(Call(_,{fn = Direct g; _}),c) when g = f -> sum [(1, 0); recursive_calls f c]
  | Seq(_,c)                                     -> sum [recursive_calls f c]
  | Join(_,c,d)                                  -> sum (List.map (recursive_calls f) [c; d])
  | c -> sum (List.map (recursive_calls f) (branches c))

(** Greatest number of recursive calls during one execution of the code. *)
let rec depth_calls : string -> code -> int = fun f c ->
  let max l = List.fold_left max 0 (List.map (depth_calls f) l) in
  match c with
  | Tail {fn = Direct g; _} when g = f           -> 1
  | Seq(Call(_,{fn = Direct g; _}),c) when g = f -> 1 + depth_calls f c
  | Seq(_,c)                                     -> depth_calls f c
  | Join(_,c,d)                                  -> depth_calls f c + depth_calls f d
  | c                                            -> max (branches c)

(** LLVM never inlines a function in itself. So we give it copies: the function calls
    the first one, which calls the second one, etc., and the last one calls the
    function. *)
let copies : low_fun -> int = fun f ->
  if !level = "-O0" || !level = "-O1" then 0 else
  match recursive_calls f.name f.code with
  | (1, n) when n <= 100 -> 3
  | (2, n) when n <= 100 -> 2
  | _                    -> 0

(** Print a function, or a copy of it, called [name]. The recursive calls which are not
    tail calls use the function [next]. *)
let print_llvm :
      (string -> bool) -> (string -> bool) -> bool -> int -> (string -> string) -> Buffer.t ->
      low_fun -> string -> string -> unit =
  fun allocates has_hp parallel index_bits str b f name next ->
  let pr fmt = Printf.bprintf b fmt in
  let fresh x = Printf.sprintf "%s.%d" x (new_id ()) in
  let label () = fresh "L" in
  let block = ref "entry" in
  let start l = pr "%s:\n" l; block := l in
  let set fmt =
    let x = fresh "%v" in
    Printf.ksprintf (fun s -> pr "  %s = %s\n" x s; x) fmt
  in
  let value env o = match o with
    | Loc x              -> (try M.find x env with Not_found -> assert false)
    | Cst (CGlob(f,x))   -> set "load %s, ptr @%s.%s" gc f x
    | Cst c              -> llvm_const c
  in
  let numb env o = match o with
    | Cst (CNum(_,n)) -> Printf.sprintf "%Ld" n
    | Cst CUnit    -> "0"                        (* dead value *)
    | _            -> value env o
  in
  (* for the functions written in C *)
  let raw v = set "call ptr @raw(%s %s) #1" gc v in
  let of_raw p = set "call %s @val(ptr %s) #1" gc p in
  let field v i = set "getelementptr ptr, %s %s, i64 %s" gc v i in
  let load v i = set "load %s, %s %s" gc gc (field v (string_of_int i)) in
  let int v = set "ptrtoint %s %s to i64" gc v in
  let atomic v = set "trunc i64 %s to i1" (int v) in
  let own = has_hp f.name in
  (* the blocks which do not exist, with their registers *)
  let groups = Hashtbl.create 11 in
  let group o = match o with Loc x -> Hashtbl.find_opt groups x | Cst _ -> None in
  let value_piece (p, l) i = if i < p.values then List.nth l i else "null" in
  let word_piece (p, l) i =
    let rec fn j ws = match ws with
      | []    -> "0"
      | k::ws -> if k = i then List.nth l (p.values + 1 + j) else fn (j+1) ws
    in
    fn 0 p.words
  in
  let header_piece (p, l) = List.nth l p.values in
  let double n = set "bitcast i64 %s to double" n in
  let ret hp vs =
    let ty = result_type ?pieces:f.pieces own f.res in
    let real r v = match r with
      | Address        -> gc ^ " " ^ v
      | Integer        -> "double " ^ double v
      | Hidden_address -> "double " ^ double (set "ptrtoint ptr %s to i64" (raw v))
    in
    let vs = List.map2 real (result_registers f.res f.pieces) vs in
    match if own then ("ptr " ^ hp) :: vs else vs with
    | [v] -> pr "  ret %s\n" v
    | vs  ->
       let add (r,i) v = (set "insertvalue %s %s, %s, %d" ty r v i, i+1) in
       pr "  ret %s %s\n" ty (fst (List.fold_left add ("undef",0) vs))
  in
  let phi ty l = 
    set "phi %s %s" ty
      (String.concat ", " (List.map (fun (v,l) -> Printf.sprintf "[%s, %%%s]" v l) l))
  in
  (* Test with a value for each case *)
  let choose ?(prof="") c ty yes no =
    let (l1, l2, l3) = (label (), label (), label ()) in
    pr "  br i1 %s, label %%%s, label %%%s%s\n" c l1 l2 prof;
    start l1; let v1 = yes () in let b1 = !block in pr "  br label %%%s\n" l3;
    start l2; let v2 = no () in let b2 = !block in pr "  br label %%%s\n" l3;
    start l3; phi ty [(v1,b1); (v2,b2)]
  in
  let header v =
    let load ty v =
      let p = set "getelementptr i64, %s %s, i64 -1" ty v in
      if parallel then set "load atomic i64, %s %s monotonic, align 8" ty p
      else set "load i64, %s %s, !tbaa !7" ty p
    in
    (* it is even, and gives the new address, if the block has moved: see GC.md *)
    let w = load gc v in
    choose ~prof:", !prof !3" (set "trunc i64 %s to i1" w) "i64" (fun () -> w)
      (fun () -> load "ptr" (set "inttoptr i64 %s to ptr" w))
  in
  let is_raw p = set "icmp slt i64 %s, 0" (int p) in
  (* the type of an integer, from its mark, and the mark from 3 bits of a word *)
  let type_code p = set "lshr i64 %s, 1" (set "sub i64 -3, %s" (int p)) in
  let mark_at h bit =
    let code = set "and i64 %s, 7" (set "lshr i64 %s, %d" h bit) in
    set "inttoptr i64 %s to %s" (set "sub i64 -3, %s" (set "shl i64 %s, 1" code)) gc in
  let atoms_index v = set "ashr i64 %s, 1" (int v) in
  let index_in h = set "and i64 %s, %d" (set "lshr i64 %s, 32" h) (1 lsl index_bits - 1) in
  let atomic_op env o = match group o with
    | Some g -> set "xor i1 %s, true" (set "trunc i64 %s to i1" (header_piece g))
    | None   -> atomic (value env o)
  in
  let tag env t o =
    let (atom, block) = match group o with
      | Some g -> let h = header_piece g in
                  ((fun () -> set "lshr i64 %s, 1" h), (fun () -> index_in h))
      | None   -> let v = value env o in
                  ((fun () -> atoms_index v), (fun () -> index_in (header v)))
    in
    match t with
    | Atoms_tag  -> atom ()
    | Blocks_tag -> block ()
    | Any_tag    -> choose (atomic_op env o) "i64" atom block
    | Same_tag n ->
       let i = atom () in
       set "select i1 %s, i64 %s, i64 %d" (atomic_op env o) i n
  in
  let is_young v = set "call i1 @pml_young(ptr %s) #1" (raw v) in
  (* is the block [f.fresh] still in a minor heap? *)
  let young_key = "%young" in
  let test env t = match t with
    | Atomic o       -> atomic_op env o
    | Block o        -> set "xor i1 %s, true" (atomic_op env o)
    | Has_tag(t,o,n,m) ->
       (* a bit is enough, and LLVM knows how to simplify this test *)
       let rec bit i = if (n lxor m) lsr i land 1 = 1 then i else bit (i + 1) in
       let i = bit 0 in
       let b = set "trunc i64 %s to i1" (set "lshr i64 %s, %d" (tag env t o) i) in
       if n lsr i land 1 = 1 then b else set "xor i1 %s, true" b
    | Is_raw o       -> is_raw (value env o)
    | Young o        -> is_young (value env o)
    | Zero o         -> set "icmp eq i64 %s, 0" (numb env o)
    | Done o         ->
       set "icmp ne i32 %s, 0"
         (set "call i32 @pml_is_done(ptr %s) #1" (raw (value env o)))
    | Taken o        ->
       set "icmp eq i32 %s, 0"
         (set "call i32 @pml_take_task(ptr %s) #1" (raw (value env o)))
  in
  (* The function and its arguments, and whether it takes the allocation pointer. *)
  let call self env hp c =
    (* the closure given to [save] or [delim] contains the address of its code *)
    let args = match (c.fn, c.args) with
      | (Runtime _, Cst (CCode _)::l) -> l
      | (_, l)                        -> l
    in
    let args = pass_args b (List.map (value env) args) in
    let raws = List.map (fun o -> "double " ^ double (numb env o)) c.raws in
    let args = with_raws args raws in
    let (fn, takes) = match c.fn with
      | Direct g  -> ("@" ^ (if g = f.name then self else g), has_hp g)
      | Runtime f -> ("@pml_" ^ f, true)
      | Closure o -> (set "load ptr, %s %s" gc (value env o), true)
    in
    let args = if takes then ("ptr " ^ hp) :: args else args in
    let args = String.concat ", " args in
    let attr = match c.alloc with `Fun f when not (allocates f) -> 1 | _ -> 0 in
    let ty = result_type ?pieces:c.pieces takes c.res in
    (Printf.sprintf "%s %s(%s) #%d" ty fn args attr, takes)
  in
  (* the values are in the order of [parts] *)
  let result env hp (c : call) =
    let l = result_registers c.res c.pieces in
    let (kind, pieces) = (c.res, c.pieces) in
    let (c, takes) = call next env hp c in
    let r = set "call %s" c in
    let ty = result_type ?pieces takes kind in
    let part i reg =
      let i = if takes then i + 1 else i in
      let v = if takes || List.length l > 1 then set "extractvalue %s %s, %d" ty r i else r in
      match reg with
      | Address        -> v
      | Integer        -> set "bitcast double %s to i64" v
      | Hidden_address -> of_raw (set "inttoptr i64 %s to ptr" (set "bitcast double %s to i64" v))
    in
    let hp = if takes && own then set "extractvalue %s %s, 0" ty r else hp in
    (hp, List.mapi part l)
  in
  let operands env =
    List.map2 (fun raw o -> if raw then numb env o else value env o) in
  let rec emit env hp reserved join c = match c with
    | Ret l              ->
       ret hp (operands env (List.map ((=) Integer) (result_registers f.res f.pieces)) l)
    | Yield l            ->
       let j = match join with Some j -> j | None -> assert false in
       let vs = operands env j.raws_join l in
       j.from <- (vs, hp, !block) :: j.from;
       pr "  br label %%%s\n" j.label
    | Tail c             ->
       let takes = match c.fn with Direct f -> has_hp f | _ -> true in
       if takes = own && c.res = f.res && c.pieces = f.pieces then
         let (c, _) = call f.name env hp c in
         let r = set "musttail call %s" c in
         pr "  ret %s %s\n" (result_type ?pieces:f.pieces own f.res) r
       else
         let (hp, vs) = result env hp c in ret hp vs
    | Join(xs,c,d)       ->
       let j = { label = label (); raws_join = List.map snd xs; from = [] } in
       emit env hp false (Some j) c;
       if j.from <> [] then
         begin
           start j.label;
           let env = if quiet allocates c then env else M.remove young_key env in
           let add (env, i) (x, raw) =
             let from = List.map (fun (vs,_,l) -> (List.nth vs i, l)) j.from in
             (M.add x (phi (if raw then "i64" else gc) from) env, i+1)
           in
           let (env, _) = List.fold_left add (env, 0) xs in
           let hp =
             if own then phi "ptr" (List.map (fun (_,h,l) -> (h,l)) j.from) else hp in
           emit env hp false join d
         end
    | If(l,d)            ->
       (* The branch with a recursive call is more likely, because the other one is only
          used once at the end. This is false if there are several calls: a binary tree
          has as many leaves as nodes. *)
       let calls c = depth_calls f.name c in
       let prof c = match (l, calls c, calls d) with
         | ([_], 1, 0) -> ", !prof !1"
         | ([_], 0, 1) -> ", !prof !2"
         | _           -> ""
       in
       let fn (t,c) =
         let t = test env t in
         let (l1, l2) = (label (), label ()) in
         pr "  br i1 %s, label %%%s, label %%%s%s\n" t l1 l2 (prof c);
         start l1; emit env hp false join c;
         start l2
       in
       List.iter fn l; emit env hp false join d
    | Switch(t,o,l)      ->
       let i = tag env t o in
       let l = List.map (fun (n,c) -> (n, label (), c)) l in
       let (cases, (_,default,_)) = match List.rev l with
         | d::l -> (List.rev l, d)
         | []   -> assert false
       in
       pr "  switch i64 %s, label %%%s [%s]\n" i default
         (String.concat " "
            (List.map (fun (n,l,_) -> Printf.sprintf "i64 %d, label %%%s" n l) cases));
       List.iter (fun (_,l,c) -> start l; emit env hp false join c) l
    | Abort s            ->
       pr "  call void @pml_abort(ptr %s) #1\n  unreachable\n" (str s)
    | Throw(k,o)         ->
       let k = raw (value env (Loc k)) in
       pr "  call void @pml_restore(ptr %s, ptr %s, ptr %s)\n  unreachable\n" hp k
         (raw (value env o))
    | Seq(i,c)           ->
       let env = if keeps_young allocates i then env else M.remove young_key env in
       let next ?(hp=hp) ?(reserved=reserved) env = emit env hp reserved join c in
       let bind ?hp ?reserved x v = next ?hp ?reserved (M.add x v env) in
       (* The memory for a number of words that is only known by the program. *)
       let room hp nb =
         let size = set "shl i64 %s, 3" nb in
         let full = set "icmp ne i32 %s, 0"
                      (set "call i32 @pml_full(ptr %s, i64 %s) #1" hp size) in
         let hp = choose ~prof:", !prof !0" full "ptr"
                    (fun () -> set "call ptr @pml_collect(ptr %s, i64 %s)" hp size)
                    (fun () -> hp) in
         (hp, set "getelementptr ptr, ptr %s, i64 %s" hp nb)
       in
       (* The bits of an element whose representation is known. *)
       let elem_bits (a : Repr.array) l = match (a.elements, l) with
         | (Numbers _, [r])          -> numb env r
         | (Small _, [o])            -> atoms_index (value env o)
         | (Values, [o])             -> set "ptrtoint ptr %s to i64" (raw (value env o))
         | (Dynamic, [p;r])          ->
            let p = value env p in
            set "select i1 %s, i64 %s, i64 %s" (is_raw p) (numb env r)
              (set "ptrtoint ptr %s to i64" (raw p))
         | _                         -> assert false
       in
       let bits (a : Repr.array) = match a.elements with
         | Numbers k -> k.bits
         | Small n   -> n
         | _         -> 64
       in
       let first_elem (a : Repr.array) = if a.first then 2 else 1 in
       (* Write a field in a new block, at the address [v] of type [ty], and return the
          allocation pointer. *)
       let write (ty, v) hp i =
         let field_at i = set "getelementptr ptr, %s %s, i64 %s" ty v i in
         let at = set "getelementptr i64, %s %s, i64 -1" ty v in
         match i with
       | Fill(_,i,o)      ->
          let n = numb env o in
          pr "  store i64 %s, %s %s\n" n ty (field_at (string_of_int i));
          hp
       | Fill_small(_,i,s,o) ->
          let n = match s with
            | Repr.Number _ -> numb env o
            | Atoms _       -> atoms_index (value env o)
          in
          let n = set "and i64 %s, %d" n (1 lsl Repr.bits s - 1) in
          pr "  store i64 %s, %s %s\n"
            (set "or i64 %s, %s" (set "load i64, %s %s" ty at)
               (set "shl i64 %s, %d" n (32 + i))) ty at;
          hp
       | Fill_mixed(_,i,bit,n_type,p,r) ->
          (* the address is written as an integer: it must not be computed before a GC *)
          let p = value env p and n = numb env r in
          let is = is_raw p in
          let a = set "ptrtoint ptr %s to i64" (raw p) in
          pr "  store i64 %s, %s %s\n" (set "select i1 %s, i64 %s, i64 %s" is n a)
            ty (field_at (string_of_int i));
          let number = match n_type with
            | Repr.Always _ -> "0"
            | In_header b   -> set "shl i64 %s, %d" (type_code p) (32 + b) in
          let m = set "select i1 %s, i64 %s, i64 %d" is number (1 lsl (24 + bit)) in
          pr "  store i64 %s, %s %s\n"
            (set "or i64 %s, %s" (set "load i64, %s %s" ty at) m) ty at;
          hp
       | Pack(_,last,l) ->
          let bool c = set "zext i1 %s to i64" c in
          let select c a b = set "select i1 %s, i64 %s, i64 %s" c a b in
          let both a b = set "and i1 %s, %s" a b in
          let pack (h, nb) ((f : Repr.packed), p, r) =
            let p = value env p and r = numb env r in
            let a = int p in
            let number = set "icmp slt i64 %s, 0" a in
            let code = set "lshr i64 %s, 1" (set "sub i64 -3, %s" a) in
            let size = set "shl i64 8, %s" (set "and i64 %s, 3" (set "lshr i64 %s, 1" code)) in
            let small = both number (set "icmp ule i64 %s, %d" size f.room) in
            let index = set "lshr i64 %s, 1" a in
            let atom = both (set "trunc i64 %s to i1" a)
                         (set "icmp ult i64 %s, %d" index (1 lsl f.room)) in
            let inside = set "or i1 %s, %s" small atom in
            let q = set "and i64 %s, %d" (select small r index) (1 lsl f.room - 1) in
            let q = select inside (set "shl i64 %s, 4" q) "0" in
            let c = select atom "15"
                      (select small (set "or i64 %s, 8" code)
                         (select number (set "sub i64 %s, 1" code) "0")) in
            let h = set "or i64 %s, %s" h
                      (set "shl i64 %s, %d" (set "or i64 %s, %s" q c) (32 + f.bit)) in
            (* the address is written as an integer: it must not be computed before a GC *)
            let w = select number r (set "ptrtoint ptr %s to i64" (raw p)) in
            pr "  store i64 %s, %s %s\n" w ty (field_at (set "add i64 %s, %d" nb f.nb));
            let is_value = set "xor i1 %s, true" (set "or i1 %s, %s" number inside) in
            let h = set "or i64 %s, %s" h
                      (set "shl i64 %s, %s" (bool is_value) (set "add i64 %s, 24" nb)) in
            (h, set "add i64 %s, %s" nb (bool (set "xor i1 %s, true" inside)))
          in
          let (h, nb) = List.fold_left pack (set "load i64, %s %s" ty at, "0") l in
          let max = List.length l in
          (* a block is never empty *)
          let nb = match l with
            | (f,_,_)::_ when f.nb = 0 -> select (set "icmp eq i64 %s, 0" nb) "1" nb
            | _                        -> nb
          in
          let free = set "sub i64 %d, %s" max nb in
          let h = set "sub i64 %s, %s" h (set "shl i64 %s, 18" free) in
          pr "  store i64 %s, %s %s\n" h ty at;
          if not last then hp else
            set "getelementptr ptr, ptr %s, i64 %s" hp (set "sub i64 0, %s" free)
       | _ -> assert false
       in
       (* the fields are read after a possible GC, and given with their types *)
       let alloc ?more x (n,m) kind fs =
         let (hp, env) =
           if reserved then (hp, env) else
             let size = 8 * (n + m + 1 + run c) in
             let full =
               set "icmp ne i32 %s, 0"
                 (set "call i32 @pml_full(ptr %s, i64 %d) #1" hp size) in
             let young = ref [] in
             let add v = young := (v, !block) :: !young in
             let hp = choose ~prof:", !prof !0" full "ptr"
               (fun () ->
                 let hp = set "call ptr @pml_collect(ptr %s, i64 %d)" hp size in
                 (match f.fresh with
                  | Some d when M.mem young_key env -> add (is_young (M.find d env))
                  | _                               -> ());
                 hp)
               (fun () -> Option.iter add (M.find_opt young_key env); hp) in
             (hp, if !young = [] then env else M.add young_key (phi "i1" !young) env)
         in
         let fs = List.map (fun (i,f) -> (i, f ())) fs in
         let first = string_of_int (word (n,m) kind) in
         let first = match more with None -> first | Some r -> set "or i64 %s, %s" first (set "shl i64 %s, 32" r) in
         pr "  store i64 %s, ptr %s\n" first hp;
         let p = set "getelementptr ptr, ptr %s, i64 1" hp in
         List.iter (fun (i,v) ->
           pr "  store %s, ptr %s\n" v (set "getelementptr ptr, ptr %s, i64 %d" p i)) fs;
         let hp = set "getelementptr ptr, ptr %s, i64 %d" hp (n + m + 1) in
         (* the other fields are written before [of_raw]: LLVM does not know that its
            result is the same address, and would write the header several times *)
         let rec fields hp c = match c with
           | Seq((Fill(y,_,_) | Fill_small(y,_,_,_) | Fill_mixed(y,_,_,_,_,_) | Pack(y,_,_))
                 as i, c) when y = x && not (List.mem (Loc x) (written i)) ->
              fields (write ("ptr", p) hp i) c
           | _ -> (hp, c)
         in
         let (hp, c) = fields hp c in
         let p = of_raw p in
         emit (M.add x p env) hp true join c
       in
       match i with
       | Group(x,p,l) -> Hashtbl.replace groups x (p, List.map (fun y -> M.find y env) l); next env
       | Header(x,size,index,l) ->
          let add h (i,s,o) =
            let n = match s with
              | Repr.Number _ -> numb env o
              | Atoms _       -> atoms_index (value env o)
            in
            let n = set "and i64 %s, %d" n (1 lsl Repr.bits s - 1) in
            set "or i64 %s, %s" h (set "shl i64 %s, %d" n (32 + i))
          in
          bind x (List.fold_left add (string_of_int (word size (Values index))) l)
       | Move(x,o)    ->
          (match group o with
           | Some g -> Hashtbl.replace groups x g; next env
           | None   -> bind x (value env o))
       | Load(x,o,i)  ->
          bind x (match group o with
                  | Some g -> value_piece g i
                  | None   -> load (value env o) i)
       | Dyn(x,o,i)   ->
          let v = value env o in
          let size = set "and i64 %s, 1023" (set "lshr i64 %s, 8" (header v)) in
          bind x (set "load %s, %s %s" gc gc (field v (set "urem i64 %d, %s" i size)))
       | Arg(x,o)     ->
          let v = value env o in
          bind x (choose (atomic v) gc (fun () -> "null") (fun () -> load v 0))
       | Store(x,i,o) ->
          let v = value env o in
          let p = field (value env (Loc x)) (string_of_int i) in
          pr "  store %s %s, %s %s\n" gc v gc p; next env
       | Print s      ->
          pr "  call void @pml_print(ptr %s) #1\n" (str s); next ~reserved:false env
       | Tick(x,z,s) ->
          let z = raw (value env z) in
          let v = set "call ptr @pml_tick(ptr %s, ptr %s) #1" z (raw (value env s)) in
          bind ~reserved:false x (of_raw v)
       | Lazy(x,o)    ->
          let r = raw (value env o) in
          pr "  call void @pml_set_lazy(ptr %s, ptr %s) #1\n"
            (raw (value env (Loc x))) r;
          next ~reserved:false env
       | Value(x,o)   ->
          bind x (of_raw (set "call ptr @pml_result(ptr %s) #1" (raw (value env o))))
       | Start x      ->
          pr "  call void @pml_start_lazy(ptr %s) #1\n" (raw (value env (Loc x)));
          next env
       | Spawn x      ->
          pr "  call void @pml_spawn(ptr %s) #1\n" (raw (value env (Loc x))); next env
       | Call(x,cl)   ->
          let (hp, vs) = result env hp cl in
          let env = List.fold_left2 (fun env x v -> M.add x v env) env x vs in
          next ~hp ~reserved:false env
       | Last(x,o)  ->
          bind x (of_raw (set "call ptr @pml_last(ptr %s) #1" (raw (value env o))))
       | Write(x,o,fs) ->
          let fs = List.map (fun (i,o) -> (i, raw (value env o))) fs in
          let v = value env o in
          List.iter (fun (i,r) ->
            pr "  call void @pml_write(ptr %s, i64 %d, ptr %s) #1\n" (raw v) i r) fs;
          bind ~reserved:false x v
       | Plug(x,i,o,is_new) ->
          let v = value env (Loc x) and o = value env o in
          let young = match M.find_opt young_key env with
            | Some b when f.fresh = Some x ->
               if not parallel then b else
                 (* with several threads, [pml_plug] promotes the new block *)
                 let w = set "load i64, %s %s" gc (set "getelementptr i64, %s %s, i64 -1" gc v) in
                 set "and i1 %s, %s" b (set "trunc i64 %s to i1" w)
            | _                            -> is_young v
          in
          let direct =
            if is_new || not parallel then young else
              set "and i1 %s, %s" young (set "call i1 @pml_own(ptr %s) #1" (raw o))
          in
          let (l1, l2, l3) = (label (), label (), label ()) in
          pr "  br i1 %s, label %%%s, label %%%s, !prof !3\n" direct l1 l2;
          start l1;
          pr "  store %s %s, %s %s\n  br label %%%s\n" gc o gc (field v (string_of_int i)) l3;
          start l2;
          pr "  call preserve_mostcc void @pml_plug(ptr %s, i64 %d, ptr %s) #1\n  br label %%%s\n" (raw v) i (raw o) l3;
          start l3;
          next env
       | Alloc(x,n,kind,fs) ->
          alloc x n kind (List.map (fun (i,o) -> (i, fun () -> gc ^ " " ^ value env o)) fs)
       | Box(x,o,p) ->
          alloc ~more:(type_code (value env p)) x (0,1) Number [(0, fun () -> "i64 " ^ numb env o)]
       | Unbox(x,o,i)   ->
          bind x (match group o with
                  | Some g -> word_piece g i
                  | None   -> set "load i64, %s %s" gc (field (value env o) (string_of_int i)))
       | Dyn_raw(x,o,i) ->
          let v = value env o in
          let h = header v in
          let nb = set "and i64 %s, 1023" (set "lshr i64 %s, 8" h) in
          let raws = set "and i64 %s, 63" (set "lshr i64 %s, 18" h) in
          let i = set "add i64 %s, %s" nb (set "urem i64 %d, %s" i raws) in
          bind x (set "load i64, %s %s" gc (field v i))
       | Arg_raw(x,o)   ->
          let v = value env o in
          let read () = set "load i64, %s %s" gc v in
          bind x (choose (atomic v) "i64" (fun () -> "0") read)
       | Fill(x,_,_) | Fill_small(x,_,_,_) | Fill_mixed(x,_,_,_,_,_) | Pack(x,_,_) ->
          let hp = write (gc, value env (Loc x)) hp i in next ~hp env
       | Load_mixed(x,y,o,i,bit,k,atomic_) ->
          let v = value env o in
          let read () =
            let b = set "and i64 %s, %d" (header v) (1 lsl (24 + bit)) in
            choose (set "icmp ne i64 %s, 0" b) gc (fun () -> load v i)
              (fun () -> match k with
                 | Repr.Always k -> llvm_const (CMark k)
                 | In_header b   -> mark_at (header v) (32 + b))
          in
          let number () =
            set "load i64, %s %s" gc (field v (string_of_int i)) in
          if not atomic_ then
            let p = read () in next (M.add x p (M.add y (number ()) env))
          else
            let p = choose (atomic v) gc (fun () -> "null") read in
            let n = choose (atomic v) "i64" (fun () -> "0") number in
            next (M.add x p (M.add y n env))
       | Load_packed(x,y,o,{rank;bit;room;nb}) ->
          let v = value env o in
          let h = header v in
          let first = 32 + bit in
          let code = set "and i64 %s, 7" (set "lshr i64 %s, %d" h first) in
          let mark code =
            set "inttoptr i64 %s to %s"
              (set "sub i64 -3, %s" (set "shl i64 %s, 1" code)) gc in
          let (l1, l2, l3, l4, l5) = (label (), label (), label (), label (), label ()) in
          pr "  br i1 %s, label %%%s, label %%%s\n"
            (set "trunc i64 %s to i1" (set "lshr i64 %s, %d" h (first + 3))) l1 l2;
          (* in the header: a constructor, or a small integer *)
          start l1;
          let q = set "and i64 %s, %d" (set "lshr i64 %s, %d" h (first + 4)) (1 lsl room - 1) in
          let atom = set "icmp eq i64 %s, 7" code in
          let a = set "inttoptr i64 %s to %s" (set "or i64 %s, 1" (set "shl i64 %s, 1" q)) gc in
          let p1 = set "select i1 %s, %s %s, %s %s" atom gc a gc (mark code) in
          let s = set "sub i64 64, %s" (set "shl i64 8, %s" (set "lshr i64 %s, 1" code)) in
          let s = set "and i64 %s, 63" s in
          let n = set "shl i64 %s, %s" q s in
          let n1 = set "select i1 %s, i64 %s, i64 %s" (set "trunc i64 %s to i1" code)
                     (set "ashr i64 %s, %s" n s) (set "lshr i64 %s, %s" n s) in
          pr "  br label %%%s\n" l3;
          (* in a word: its position depends on the packed field which is before *)
          start l2;
          let i = if rank = 0 then string_of_int nb else
                    let before = first - rank * (room + 4) + 3 in
                    let b = set "and i64 %s, 1" (set "lshr i64 %s, %d" h before) in
                    set "sub i64 %d, %s" (nb + 1) b in
          let f = field v i in
          pr "  br i1 %s, label %%%s, label %%%s\n" (set "icmp eq i64 %s, 0" code) l4 l5;
          start l4;
          let p2 = set "load %s, %s %s" gc gc f in
          pr "  br label %%%s\n" l3;
          start l5;
          let n3 = set "load i64, %s %s" gc f in
          let p3 = mark (set "add i64 %s, 1" code) in
          pr "  br label %%%s\n" l3;
          start l3;
          let p = phi gc [(p1,l1); (p2,l4); (p3,l5)] in
          let n = phi "i64" [(n1,l1); ("0",l4); (n3,l5)] in
          next (M.add x p (M.add y n env))
       | Load_small(x,o,i,s,atomic_) ->
          let header () = match group o with
            | Some g -> header_piece g
            | None   -> header (value env o)
          in
          let read () = match s with
            | Repr.Number k ->
               let n = set "lshr i64 %s, %d" (header ()) (32 + i) in
               let n = set "trunc i64 %s to i%d" n k.bits in
               set "%s i%d %s to i64" (if k.signed then "sext" else "zext") k.bits n
            | Atoms n       ->
               let c = set "lshr i64 %s, %d" (header ()) (31 + i) in
               let c = set "or i64 %s, 1" (set "and i64 %s, %d" c (2 * (1 lsl n - 1))) in
               set "inttoptr i64 %s to %s" c gc
          in
          let (ty, none) = match s with Number _ -> ("i64", "0") | Atoms _ -> (gc, "null") in
          bind x (if atomic_ then choose (atomic_op env o) ty (fun () -> none) read else read ())
       | Size(x,k,a,b)  ->
          let (a, b) = (numb env a, numb env b) in
          let c = set "icmp %s i64 %s, %s" (if k.signed then "sgt" else "ugt") a b in
          let n = set "add i64 %s, 1" (set "sub i64 %s, %s" b a) in
          (* all the indexes: this is too much, and not 0 *)
          let n = set "select i1 %s, i64 -1, i64 %s" (set "icmp eq i64 %s, 0" n) n in
          bind x (set "select i1 %s, i64 0, i64 %s" c n)
       | New_array(x,a,k,n,first,l) ->
          let n = numb env n in
          let (repr, bits, values) = match (a.elements, l) with
            | (Dynamic, Like t) ->
               let h = header (value env t) in
               let r = set "and i64 %s, 15" (set "lshr i64 %s, 12" h) in
               let is = set "icmp eq i64 %s, 0" r in
               let b = set "shl i64 8, %s"
                         (set "lshr i64 %s, 1" (set "sub i64 %s, 1" r)) in
               (r, set "select i1 %s, i64 64, i64 %s" is b, set "zext i1 %s to i64" is)
            | (Dynamic, Element(p::_)) ->
               let r = set "call i64 @pml_repr(ptr %s) #1" (raw (value env p)) in
               let is = set "icmp eq i64 %s, 0" r in
               let b = set "shl i64 8, %s"
                         (set "lshr i64 %s, 1" (set "sub i64 %s, 1" r)) in
               (r, set "select i1 %s, i64 64, i64 %s" is b, set "zext i1 %s to i64" is)
            | (Numbers k, _)  -> (string_of_int (Repr.code k + 1), string_of_int k.bits, "0")
            | (Small n, _)    -> ("0", string_of_int n, "0")
            | _               -> ("0", "64", "1")
          in
          let size = set "call i64 @pml_array_size(i64 %s, i64 %s, i64 %d) #1"
                       n bits (first_elem a) in
          let (at, next_hp) = if a.major then ("null", hp) else
            room hp (set "call i64 @pml_minor_size(i64 %s) #1" size) in
          let flags = set "or i64 %s, %d" (set "shl i64 %s, 12" repr)
                        (if a.first then 512 else 0) in
          let flags = set "or i64 %s, %s" flags (set "shl i64 %s, 8" values) in
          let index = match k with
            | Index k      -> string_of_int (Repr.code k + 1)
            | Same_index t -> set "call i64 @pml_index(ptr %s) #1" (raw (value env t))
          in
          let flags = set "or i64 %s, %s" flags (set "shl i64 %s, 16" index) in
          let t =
            set "call ptr @pml_new_array(ptr %s, i64 %s, i64 %s, i64 %s, i64 %s) #1"
              at size flags n (numb env first) in
          (match l with
           | Element l ->
              pr "  call void @pml_fill(ptr %s, i64 %d, i64 %s, i64 %s, i64 %s) #1\n"
                t (first_elem a) n bits (elem_bits a l)
           | Like _
           | Nothing  -> ());
          next ~hp:next_hp ~reserved:false (M.add x (of_raw t) env)
       | Copy_array(x,a,o) ->
          let nb = set "call i64 @pml_copy_size(ptr %s) #1" (raw (value env o)) in
          let (at, next_hp) = if a.major then ("null", hp) else
            room hp (set "call i64 @pml_minor_size(i64 %s) #1" nb) in
          let t = set "call ptr @pml_copy(ptr %s, ptr %s) #1" at (raw (value env o)) in
          next ~hp:next_hp ~reserved:false (M.add x (of_raw t) env)
       | Copy_part(x,a,l) ->
          let (parts, bounds) = match l with
            | [t;u;lo;m;hi] -> ([t;u], [lo;m;hi])
            | [t;lo;hi]     -> ([t], [lo;hi])
            | _             -> assert false
          in
          let args = List.map (fun t -> "ptr " ^ raw (value env t)) parts
                     @ List.map (fun n -> "i64 " ^ numb env n) bounds in
          bind x (of_raw (set "call ptr @pml_%s(%s, i64 %d, i64 %d) #1"
                            (if parts = [List.hd l] then "whole" else "join")
                            (String.concat ", " args) (bits a) (first_elem a)))
       | Length(x,o)    -> bind x (set "load i64, %s %s, !tbaa !7" gc (value env o))
       | Index_mark(x,o) ->
          next (M.add x (of_raw (set "call ptr @pml_index_mark(ptr %s) #1"
                                   (raw (value env o)))) env)
       | First(x,o)     ->
          bind x (set "load i64, %s %s, !tbaa !7" gc (field (value env o) "1"))
       | Get_elem(xs,a,t,i) ->
          let t = value env t and i = numb env i in
          let data = field t (string_of_int (first_elem a)) in
          (match (a.elements, xs) with
           | (Numbers k, [x])  ->
              let p = set "getelementptr i%d, %s %s, i64 %s" k.bits gc data i in
              let n = set "load i%d, %s %s, !tbaa !8" k.bits gc p in
              bind x (if k.bits = 64 then n else
                        set "%s i%d %s to i64" (if k.signed then "sext" else "zext") k.bits n)
           | (Small n, [x])    ->
              let b = set "mul i64 %s, %d" i n in
              let p = set "getelementptr i8, %s %s, i64 %s" gc data
                        (set "lshr i64 %s, 3" b) in
              let c = set "zext i8 %s to i64" (set "load i8, %s %s" gc p) in
              let c = set "lshr i64 %s, %s" c (set "and i64 %s, 7" b) in
              let c = set "and i64 %s, %d" c (1 lsl n - 1) in
              bind x (set "inttoptr i64 %s to %s"
                        (set "or i64 %s, 1" (set "shl i64 %s, 1" c)) gc)
           | (Values, [x])     ->
              bind x (set "load %s, %s %s" gc gc (field data i))
           | (Dynamic, [x;y])  ->
              let r = set "call { ptr, i64 } @pml_get(ptr %s, i64 %s) #1" (raw t) i in
              let p = of_raw (set "extractvalue { ptr, i64 } %s, 0" r) in
              let n = set "extractvalue { ptr, i64 } %s, 1" r in
              next (M.add x p (M.add y n env))
           | _                 -> assert false)
       | Put_elem(t,a,i,l) ->
          let t = value env t and i = numb env i in
          (match (a.elements, l) with
           | (Values, [o])    ->
              pr "  call void @pml_put_value(ptr %s, i64 %s, ptr %s) #1\n" (raw t)
                (set "add i64 %s, %d" i (first_elem a)) (raw (value env o))
           | (Dynamic, [p;r]) ->
              pr "  call void @pml_put(ptr %s, i64 %s, ptr %s, i64 %s) #1\n" (raw t) i
                (raw (value env p)) (numb env r)
           | (Numbers k, [r]) ->
              let data = field t (string_of_int (first_elem a)) in
              let p = set "getelementptr i%d, %s %s, i64 %s" k.bits gc data i in
              let n = numb env r in
              let n = if k.bits = 64 then n else set "trunc i64 %s to i%d" n k.bits in
              pr "  store i%d %s, %s %s, !tbaa !8\n" k.bits n gc p
           | _                ->
              let n = elem_bits a l in
              pr "  call void @pml_put_raw(ptr %s, i64 %d, i64 %s, i64 %d, i64 %s) #1\n"
                (raw t) (first_elem a) i (bits a) n);
          next env
       | Put_all(t,a,k,l) ->
          let b = Buffer.create 1000 in
          let byte n i = Int64.(to_int (logand (shift_right_logical n (8 * i)) 255L)) in
          List.iter (fun n -> for i = 0 to k.bits / 8 - 1 do Buffer.add_char b (Char.chr (byte n i)) done) l;
          let s = str (Buffer.contents b) in
          pr "  call void @pml_put_all(ptr %s, i64 %d, ptr %s, i64 %d) #1\n" (raw (value env t)) (first_elem a) s (Buffer.length b);
          next env
       | Fit(x,y,t,p,r) ->
          let t0 = value env t and p0 = value env p in
          let nb = set "call i64 @pml_fit_size(ptr %s, ptr %s) #1" (raw t0) (raw p0) in
          let (l1, l2) = (label (), label ()) in
          let l0 = !block in
          pr "  br i1 %s, label %%%s, label %%%s, !prof !3\n"
            (set "icmp eq i64 %s, 0" nb) l2 l1;
          start l1;
          let (hp1, hp2) = room hp nb in
          pr "  call void @pml_fit(ptr %s, ptr %s, ptr %s, i64 %s) #1\n" hp1
            (raw (value env t)) (raw (value env p)) (numb env r);
          let t1 = of_raw (set "call ptr @pml_fit_array() #1") in
          let p1 = of_raw (set "call ptr @pml_fit_element() #1") in
          let b = !block in
          pr "  br label %%%s\n" l2;
          start l2;
          let u = phi gc [(t0,l0); (t1,b)] in
          let q = phi gc [(p0,l0); (p1,b)] in
          let hp = phi "ptr" [(hp,l0); (hp2,b)] in
          next ~hp ~reserved:false (M.add x u (M.add y q env))
       | Open(x,y,o)    ->
          let v = value env o in
          let atom = set "or i1 %s, %s" (atomic v) (set "icmp eq %s %s, null" gc v) in
          let boxed = choose atom "i1" (fun () -> "false")
                        (fun () -> set "icmp ne i64 %s, 0" (set "and i64 %s, %d" (header v) boxed_flag)) in
          let n = choose boxed "i64" (fun () -> set "load i64, %s %s" gc v) (fun () -> "0") in
          let p = choose boxed gc (fun () -> mark_at (header v) 32) (fun () -> v) in
          next (M.add x p (M.add y n env))
       | Call_c(x,e,l) ->
          let arg (o,a) = match a with
            | None   -> "i64 " ^ numb env o
            | Some ((a : Repr.array), k) ->
               let t = value env o in
               if a.elements = Dynamic then pr "  call void @pml_check_array(ptr %s, i64 %d) #1\n" (raw t) (Repr.code k + 1);
               "ptr " ^ raw (field t (string_of_int (first_elem a))) in
          let l = List.map arg l in
          if Prim.may_wait e then
            let args = l @ List.init (4 - List.length l) (fun _ -> "i64 0") in
            let r = set "call { ptr, i64 } @pml_call_c(ptr %s, ptr @%s, %s)" hp (C_stubs.name e)
                      (String.concat ", " args) in
            let hp = set "extractvalue { ptr, i64 } %s, 0" r in
            bind ~hp ~reserved:false x (set "extractvalue { ptr, i64 } %s, 1" r)
          else
          bind x (set "call i64 @%s(%s) #1" (C_stubs.name e) (String.concat ", " l))
       | Prim(x,k,o,os,res) ->
          let v = llvm_prim (fun s -> set "%s" s) k o (List.map (numb env) os) in
          bind x (match res with
            | None       -> v
            | Some (t,f) ->
               let (t, f) = (value env t, value env f) in
               set "select i1 %s, %s %s, %s %s" v gc t gc f)
  in
  let ps = f.params @ (if f.env then ["env"] else []) in
  let (args, start) = get_args b ps f.raws in
  let args = if own then "ptr %hp" :: args else args in
  pr "; %s\ndefine internal %s @%s(%s) %s#%d gc \"statepoint-example\" {\nentry:\n"
    f.where (result_type ?pieces:f.pieces own f.res) name (String.concat ", " args)
    (if name = f.name then "" else "alwaysinline ") (if allocates f.name then 0 else 1);
  start ();
  let env = List.fold_left (fun env x -> M.add x ("%" ^ x) env) M.empty (ps @ f.raws) in
  let env = if f.fresh = None then env else M.add young_key "true" env in
  emit env (if own then "%hp" else "null") false None (sink allocates f.code);
  pr "}\n\n"

(** Print the whole program: functions, and definitions of the global variables in their
    order. *)
let llvm_program allocates has_hp is_used parallel index_bits nums externs statics funs main ch =
  let b = Buffer.create 100000 in
  let data = Buffer.create 10000 in
  let pr fmt = Printf.bprintf b fmt in
  let str s =
    let name = Printf.sprintf "@str.%d" (new_id ()) in
    let c = Buffer.create 100 in
    String.iter (fun x -> Printf.bprintf c "\\%02X" (Char.code x)) s;
    Printf.bprintf data "%s = private constant [%d x i8] c\"%s\\00\"\n" name
      (String.length s + 1) (Buffer.contents c);
    name
  in
  let print f =
    let n = copies f in
    let name i = if i = 0 || i > n then f.name else Printf.sprintf "%s.copy%d" f.name i in
    for i = 0 to n do print_llvm allocates has_hp parallel index_bits str b f (name i) (name (i + 1)) done;
    if is_used f then
      let code =
        if f.env then f.name else
          begin
            let list l = String.concat ", " l in
            let (args, start) = get_args b (f.params @ ["env"]) f.raws in
            let ty = result_type true f.res in
            pr "define internal %s @%s_env(%s) #%d gc \"statepoint-example\" {\n"
              ty f.name (list ("ptr %hp" :: args))
              (if allocates f.name then 0 else 1);
            start ();
            let args = with_raws (pass_args b (List.map ((^) "%") f.params))
                         (List.map (Printf.sprintf "double %%%s.d") f.raws) in
            if has_hp f.name then
              pr "  %%r = musttail call %s @%s(%s)\n  ret %s %%r\n}\n\n"
                ty f.name (list ("ptr %hp" :: args)) ty
            else
              begin
                let v = result_type false f.res in
                pr "  %%v = call %s @%s(%s) #1\n" v f.name (list args);
                pr "  %%r0 = insertvalue %s undef, ptr %%hp, 0\n" ty;
                let mixed = f.res = Repr.Mixed in
                let add i raw =
                  let t = if raw then "double" else gc in
                  if mixed then pr "  %%p%d = extractvalue %s %%v, %d\n" i v i;
                  pr "  %%r%d = insertvalue %s %%r%d, %s %s, %d\n" (i+1) ty i t
                    (if mixed then Printf.sprintf "%%p%d" i else "%v") (i+1)
                in
                List.iteri add (parts f.res);
                pr "  ret %s %%r%d\n}\n\n" ty (List.length (parts f.res))
              end;
            f.name ^ "_env"
          end
      in
      let n = if f.lazy_ <> NoLz then 3 else 1 in
      let slots = if n = 3 then ", ptr null, ptr null" else "" in
      Printf.bprintf data "@%s_clos = internal global { i64, ptr%s } { i64 %d, ptr @%s%s }\n"
        f.name (if n = 3 then ", ptr, ptr" else "") (word (0,n) Static) code slots
  in
  let num (code, n) =
    Printf.bprintf data "@num.%d.%Lu = private constant { i64, i64 } { i64 %d, i64 %Ld }\n"
      code n (word (0,1) Static lor boxed_flag lor (code lsl 32)) n
  in
  List.iter num nums;
  let static (id, (header, words)) =
    let word w = match w with
      | Const c -> (gc, llvm_const c)
      | Int n   -> ("i64", Int64.to_string n)
    in
    let words = ("i64", Int64.to_string header) :: List.map word words in
    let list f = String.concat ", " (List.map f words) in
    Printf.bprintf data "@data.%d = private constant { %s } { %s }\n" id
      (list fst) (list (fun (t,w) -> t ^ " " ^ w))
  in
  List.iter static statics;
  List.iter print funs;
  let global e = match e with
    | CGlob(f,x) -> Printf.sprintf "@%s.%s" f x
    | _          -> assert false
  in
  pr "define void @pml_main(ptr %%hp0) noinline #0 gc \"statepoint-example\" {\n";
  let hp = ref "%hp0" in
  let none = String.concat ", " (with_raws (pass_args b []) []) in
  let fn (e, name) =
    let i = new_id () in
    let g = global e in
    Printf.bprintf data "%s = internal global %s null\n" g gc;
    pr "  call void @pml_add_static(ptr %s) #1\n" g;
    if has_hp name then
      begin
        pr "  %%r.%d = call { ptr, ptr addrspace(1) } @%s(ptr %s, %s)\n" i name !hp
          none;
        pr "  %%v.%d = extractvalue { ptr, ptr addrspace(1) } %%r.%d, 1\n" i i;
        pr "  %%hp.%d = extractvalue { ptr, ptr addrspace(1) } %%r.%d, 0\n" i i;
        hp := Printf.sprintf "%%hp.%d" i
      end
    else pr "  %%v.%d = call %s @%s(%s) #1\n" i gc name none;
    pr "  %%p.%d = call ptr @raw(%s %%v.%d) #1\n" i gc i;
    pr "  %%q.%d = call ptr @pml_global(ptr %%p.%d) #1\n" i i;
    pr "  %%w.%d = call %s @val(ptr %%q.%d) #1\n" i gc i;
    pr "  store %s %%w.%d, ptr %s\n" gc i g
  in
  List.iter fn main;
  pr "  ret void\n}\n";
  Printf.fprintf ch "; %s\n" (if parallel then "PARALLEL" else "");
  output_string ch prelude;
  output_string ch float_functions;
  let declare (e : Prim.extern) =
    Printf.fprintf ch "declare i64 @%s(%s)\n" (C_stubs.name e)
      (String.concat ", " (List.map (function Prim.Number _ -> "i64" | Table _ -> "ptr") e.args)) in
  List.iter declare externs;
  Buffer.output_buffer ch data; output_char ch '\n';
  Buffer.output_buffer ch b
