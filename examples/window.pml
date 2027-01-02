// The scene of examples/balls.pml with an interface: a ball becomes smaller when it is clicked, and the buttons act on both.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_proofs
include lib.float32
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.event
include lib.drawing
include lib.scene
include lib.control
include lib.app
include examples.balls

type document = { sizes : sizes ; wanted : bool ; clicks : uint64 }
type action = [ Ball of message ; Reset ; Wall ]
val no_ball : sizes = { red = 0.5f32, green = 0.4f32 }
val act : action ⇒ document ⇒ document = fun a d {
  case a {
    Ball[m] → { sizes = step m d.sizes, wanted = d.wanted, clicks = d.clicks + 1u64 }
    Reset   → { sizes = no_ball, wanted = d.wanted, clicks = 0u64 }
    Wall    → { sizes = d.sizes, wanted = not d.wanted, clicks = d.clicks } } }

val reset : control⟨held,action⟩ = button "Start again" Reset
val picture_of : document ⇒ scene⟨action⟩ = fun d {
  let l : scene⟨message⟩ = balls d.sizes; let l : scene⟨message⟩ = if d.wanted { l } else { case l { [] → [] | _ :: l → l } };
  map_scene (fun m { Ball[m] }) l }

// The button gives the first document again, whatever the document and the place of the click.
val reset_law : ∀h∈theme, ∀b∈box, ∀p∈mouse, ∀s∈held, ∀d∈document, p.button ≡ 1u64 ⇒ s.held ≡ true ⇒ is_in b p.place ≡ true ⇒
  (fold_left (fun d m { act m d }) d (reset.react h b Release[p] s).messages).sizes ≡ no_ball = fun h b p s d _ _ _ { qed }

val program : app⟨document,action⟩ =
  { start = { sizes = no_ball, wanted = true, clicks = 0u64 }, step = act, finished = fun _ { false }, clock = no_clock, effects = no_effects
  , view = fun d {
      margin 12u64 (above (canvas 1u64 200u64 150u64 (picture_of d))
        (beside reset (beside (check_box "Wall" d.wanted Wall) (beside space_beside (label (concat ("Clicks: " :: decimal d.clicks :: []))))))) } }
val main : {} =
  try fail { run_app program "Balls" 640u64 480u64 fail } with e { print_str (error_name e); print "\n" }
