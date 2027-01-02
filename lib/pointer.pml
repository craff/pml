// The form of the mouse. It says what a click does at its place: [Hand] for a button, [Beam] in a text, [Grab] for what moves with the mouse, and the
// two last ones for a border that moves to the sides, or up and down.
include lib.uint64

type pointer = [ Arrow ; Hand ; Beam ; Grab ; Sideways ; Upright ]
val pointer_number : pointer ⇒ uint64 = fun k { case k { Arrow → 0u64 | Hand → 1u64 | Beam → 2u64 | Grab → 3u64 | Sideways → 4u64 | Upright → 5u64 } }
