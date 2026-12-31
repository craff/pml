// A function that gives {} and one that gives a machine integer both end with a call to [fail]:
// they have the same convention for the results.
include lib.nat
include lib.uint64
include lib.error

val f : uint64 ⇒ neg⟨{}⟩ → uint64 = fun n fail { if n =? 0u64 { fail {} } else { n } }
val g : uint64 ⇒ neg⟨{}⟩ → {} = fun n fail {
  let c = f n fail; if c =? 7u64 { {} } else { fail {} } }
// The same with a variable.
val h : ∀a, a ⇒ uint64 ⇒ neg⟨{}⟩ → a = fun x n fail {
  let c = f n fail; if c =? 7u64 { x } else { fail {} } }
// In a field, and in a global variable.
val field : { u : {} ; n : nat } ⇒ uint64 ⇒ neg⟨{}⟩ → {} = fun r n fail {
  let c = f n fail; if c =? 7u64 { r.u } else { fail {} } }
val global : {} = print "start\n"
val same_global : uint64 ⇒ neg⟨{}⟩ → {} = fun n fail {
  let c = f n fail; if c =? 7u64 { global } else { fail {} } }
val step : ∀a, (neg⟨{}⟩ → a) ⇒ neg⟨{}⟩ → a = fun body fail {
  let r = catch body (fun e { fail e }); print "x"; r }

val _ : {} = try fail { step (fun fail { g 7u64 fail }) fail; print " done\n" } with e { print " error\n" }
val _ : {} = try fail { step (fun fail { g 8u64 fail }) fail; print " done\n" } with e { print " error\n" }
val _ : {} = try fail { step (fun fail { g 0u64 fail }) fail; print " done\n" } with e { print " error\n" }
val _ : {} = try fail { step (fun fail { h {} 7u64 fail }) fail; print " done\n" } with e { print " error\n" }
val _ : {} = try fail { step (fun fail { h {} 0u64 fail }) fail; print " done\n" } with e { print " error\n" }
val _ : {} = try fail { step (fun fail { field { u = {}, n = 3 } 7u64 fail }) fail; print " done\n" } with e { print " error\n" }
val _ : {} = try fail { step (fun fail { same_global 7u64 fail }) fail; print " done\n" } with e { print " error\n" }
val _ : {} = try fail { step (fun fail { same_global 8u64 fail }) fail; print " done\n" } with e { print " error\n" }
