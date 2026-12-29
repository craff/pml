include lib.nat
include lib.option
include lib.list
include lib.append_list
include tests.compute.print

val l : list⟨nat⟩ = 1 :: 2 :: 3 :: []

val t1 : {} = print_l (map (fun x { x * x }) l)
val t2 : {} = print_l (rev l @ l)
val t3 : {} = println_nat (sum l + length l)
val t4 : {} = println_nat (fold_right (fun x y { x + 2 * y }) l 0)
val fs : list⟨nat ⇒ nat⟩ = succ :: add 3 :: mul 2 :: []
val compose : list⟨nat ⇒ nat⟩ ⇒ nat ⇒ nat = fun fs x { fold_left (fun x f { f x }) x fs }
val t5 : {} = println_nat (compose fs 1)
val t6 : {} = iter print_nat l; print "\n"
val t7 : {} = delim { iter2 (fun x { print_nat x; print ";" }) l }; print "\n"

val t8 : {} = print_o (head l)
val t9 : {} = print_o (map_option succ (head (nil : list⟨nat⟩)))

val t10 : {} =
  print_l (alist_to_list (alist_app (list_to_alist l) (list_to_alist (rev l))))

// List of functions, of functions of functions and of lists.
val t11 : {} = print_l (map (fun f { f 3 }) (map add l))
val t12 : {} = print_l (map sum (map (fun x { x :: x :: [] }) l))
val t13 : {} =
  print_l (map (fun g { g (fun x { x * 2 }) }) (map (fun x f { f x }) l))
