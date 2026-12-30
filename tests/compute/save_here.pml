// Continuations that are not used after the end of [save]: the stack is not copied for them.
include lib.bool
include lib.nat
include lib.list
include lib.either
include lib.error
include tests.compute.print

val rec numbers : nat ⇒ list⟨nat⟩ = fun n { case n { Zero → [] | S[p] → n :: numbers p } }
val rec add_all : list⟨nat⟩ ⇒ nat = fun l { case l { [] → 0 | x :: l → x + add_all l } }

// The error comes from many frames above, that allocate.
val rec product : list⟨nat⟩ ⇒ neg⟨nat⟩ → nat = fun l fail {
  case l {
    []     → 1
    x :: l → case x { Zero → fail (add_all (numbers 20)) | S[p] → let r = product l fail; add_all (numbers 3) + r }
  } }
val total : list⟨nat⟩ → nat = fun l { catch (product l) (fun n { n + 1000 }) }

// The inner error goes to the outer one.
val nested : nat ⇒ nat → nat = fun a b {
  catch (fun out {
    let r = catch (fun fail { case a { Zero → fail 1 | S[_] → case b { Zero → out 2 | S[_] → a + b } } })
              (fun n { 10 + n });
    r + 100 }) (fun n { 20 + n }) }

// The error is not used by the function that receives it, but later.
type choice = either⟨nat → {}, nat⟩
val later : nat ⇒ {} → {} = fun n u {
  let c : choice = catch (fun fail {
    // this continuation starts again after the end of [catch]
    let x : choice = save h { InL[fun y { restore h InR[y] }] };
    case x { InL[f] → InL[f]
           | InR[n] → let s = add_all (numbers 30); case n { Zero → fail s | S[_] → InR[n + s] } }
  }) (fun n { InR[1000 + n] });
  case c { InL[f] → print "first "; f n | InR[n] → print_nat n; print "\n" } }

// The continuation is in the result: the stack is copied.
val again : nat ⇒ {} → {} = fun n u {
  let x : choice = save h { InL[fun y { restore h InR[y] }] };
  case x { InL[f] → print "copy "; f n | InR[n] → print_nat n; print "\n" } }
close product total nested later again numbers add_all

val rec below : nat ⇒ ({} → {}) ⇒ nat → nat = fun n f acc {
  case n { Zero → f {}; acc | S[p] → let r = below p f acc; S[r] } }
close below
val main : {} = delim {
  print_nat (total (numbers 60)); print "\n";
  print_nat (total (3 :: 2 :: 0 :: 5 :: [])); print "\n";
  print_nat (nested 0 1); print " "; print_nat (nested 1 0); print " "; print_nat (nested 1 1); print "\n";
  print_nat (below 200 (later 5) 0); print "\n"; print_nat (below 200 (later 0) 0); print "\n";
  print_nat (below 50 (again 5) 0); print "\n" }
