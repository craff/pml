// The scene of examples/balls.pml: its picture, the object of each pixel, and for the card the text and the variables of each object.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.uint8
include lib.float32
include lib.float_string
include lib.array
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.environment
include lib.shader
include lib.picture
include lib.scene
include examples.balls
val rec objects : ∀m, scene⟨m⟩ ⇒ uint64 → fails⟨io_error⟩ →ꜝ {} = fun l n fail {
  case l {
    []     → {}
    o :: l →
      let name = concat ("scene_" :: decimal n :: []);
      write_file (concat (name :: ".wgsl" :: [])) (wgsl o.layout o.shape) fail;
      write_file (concat (name :: ".values" :: [])) (concat (map (fun x { concat (f32_to_string x :: "\n" :: []) }) (o.layout.write o.values))) fail;
      objects l (n + 1u64) fail } }
val clicks : sizes ⇒ pos64 ⇒ uint64 ⇒ str = fun d w h {
  array_init 0u64 (w * h - 1u64) (fun i { case click_scene (balls d) w h (i % w) (i / w) { None → '0' | Some[m] → case m { Red → '1' | Green → '2' } } }) }
val main : {} =
  try fail {
    // the checker stops at a function of C: it would be very slow to compute the picture
    let _ = variable "HOME";
    let d : sizes = { red = 0.5f32, green = 0.4f32 };
    write_file "scene.ppm" (ppm (draw_scene black (balls d) 320u64 240u64)) fail;
    write_file "scene.clicks" (clicks d 320u64 240u64) fail;
    objects (balls d) 0u64 fail }
  with e { print_str (error_name e) }
