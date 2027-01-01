// Each shader, drawn by the processor, and its text for the card.
include lib.bool
include lib.list
include lib.uint64
include lib.float32
include lib.float_string
include lib.string
include lib.string_print
include lib.chars
include lib.error
include lib.file
include lib.shader
include lib.picture
include examples.shaders
val both : ∀u:ο→ο, str ⇒ layout⟨u⟩ ⇒ shader⟨u⟩ ⇒ u⟨float32⟩ ⇒ fails⟨io_error⟩ →ꜝ {} = fun name l s u fail {
  write_file (concat (name :: ".wgsl" :: [])) (wgsl l s) fail; write_file (concat (name :: ".ppm" :: [])) (ppm (draw s u 320u64 240u64)) fail;
  write_file (concat (name :: ".values" :: [])) (concat (map (fun x { concat (f32_to_string x :: "\n" :: []) }) (l.write u))) fail }
val main : {} =
  try fail {
    both "triangle" no_layout triangle {} fail; both "bands" no_layout bands {} fail; both "mandelbrot" no_layout mandelbrot {} fail;
    both "round" disk_layout round { cx = 0.25f32, cy = -0.5f32, size = 0.4f32 } fail }
  with e { print_str (error_name e) }
