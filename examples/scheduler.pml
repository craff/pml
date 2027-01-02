// A scheduler for tasks that wait, written with continuations. A task that waits gives the rest of its
// computation to the scheduler, which gives back its own continuation when the task starts again: the
// task always has the current one, and not the one of its beginning.
include lib.nat
include lib.list

// What a task says to the scheduler: it is finished, or here is the rest.
type rec step = [ Done ; Wait of (step → {}) → {} ]
type out = step → {}
type task = out → {}

// Stop here: the scheduler gets the rest of the task. The result is the new scheduler.
val wait : out → out = fun out {
  save k { out Wait[fun o { restore k o }]; out }
}
val rec print_from : nat ⇒ nat ⇒ out → out = fun a n out {
  case n { 0 → out | S[p] → print_nat a; print " "; let out = wait out; print_from a p out }
}
val counter : nat ⇒ nat ⇒ task = fun a n out { let out = print_from a n out; out Done }
val start : task → step = fun t {
  save k { t (fun s { restore k s }); Done }
}
// Each task in turn. The first argument is a bound for the number of steps.
val rec run : nat ⇒ list⟨task⟩ → list⟨task⟩ → {} = fun fuel now later {
  case fuel {
    0 → print "no fuel\n"
    S[f] →
      case now {
        [] → case later { [] → print "end\n" | _::_ → run f (rev later) [] }
        t::now → case start t {
          Done → run f now later
          Wait[t] → run f now (t :: later) }
      }
  }
}
val main : {} = delim { run 100 (counter 1 3 :: counter 2 5 :: counter 3 1 :: []) [] }
