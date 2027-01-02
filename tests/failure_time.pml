// The time to find an error does not depend exponentially upon the number of lets before it.
include lib.bool
include lib.nat

type both⟨n⟩ = ∃m, {m : m∈nat; h : m + n ≡ S[n]}
val ¬ late_error : ∀n∈nat, both⟨n⟩ = fun n {
  let f1 = fun x { x + n }; let a1 = f1 n;
  let f2 = fun x { x + a1 }; let a2 = f2 n;
  let f3 = fun x { x + a2 }; let a3 = f3 n;
  let f4 = fun x { x + a3 }; let a4 = f4 n;
  let f5 = fun x { x + a4 }; let a5 = f5 n;
  let f6 = fun x { x + a5 }; let a6 = f6 n;
  let f7 = fun x { x + a6 }; let a7 = f7 n;
  { m = a7, h = {} }
}
