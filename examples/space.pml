// A scene in the space: bricks, a cylinder and balls on a mirror.
include lib.bool
include lib.option
include lib.list
include lib.uint64
include lib.float32
include lib.shader
include lib.scene
include lib.space
include lib.solids

val xyz : float32 ⇒ float32 ⇒ float32 ⇒ vector32 = fun x y z { { x = x, y = y, z = z } }
val furnished : camera⟨float32⟩ ⇒ space⟨float32⟩ = fun camera {
  let ball = fun p r m { solid_of (sphere p r) [] m };
  let floor = solid_of (plane (xyz 0f32 0f32 0f32) (xyz 0f32 1f32 0f32)) (sphere (xyz 0f32 0f32 0f32) 4f32 :: [])
    (polished 0.35f32 (colored 0.5f32 0.5f32 0.55f32));
  { camera = camera, light = xyz -3f32 5f32 3f32
  , solids = floor :: ball (xyz -0.9f32 0.6f32 0.3f32) 0.6f32 (colored 0.9f32 0.2f32 0.15f32)
      :: ball (xyz 0.5f32 0.35f32 1.1f32) 0.35f32 (polished 0.7f32 (colored 0.8f32 0.8f32 0.8f32))
      :: app (brick (xyz 0.5f32 0f32 -0.9f32) (xyz 1.5f32 1f32 0.1f32) (colored 0.2f32 0.5f32 0.9f32))
             (tube (xyz -0.2f32 0f32 -1f32) (xyz -0.2f32 1.6f32 -1f32) 0.3f32 (colored 0.3f32 0.8f32 0.3f32)) } }
val space_scene : ∀m, quality ⇒ camera⟨float32⟩ ⇒ scene⟨m⟩ = fun q camera { case space_object q (furnished camera) None { None → [] | Some[o] → o :: [] } }
