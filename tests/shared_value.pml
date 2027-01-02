// A value that contains the same one many times: 2^22 leaves, but 22 different nodes.
type rec tree = [ Leaf ; Node of { left : tree ; right : tree } ]
val double : tree ⇒ tree = fun t { Node[{ left = t, right = t }] }
val twice : tree ⇒ tree = fun t { double (double t) }
val more : tree ⇒ tree = fun t { twice (twice (twice (twice (twice t)))) }
val close big : tree = more (more (double (double Leaf)))
