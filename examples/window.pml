// The scene of examples/balls.pml in a window: a ball becomes smaller when it is clicked.
include lib.bool
include lib.list
include lib.uint64
include lib.float32
include lib.string
include lib.string_print
include lib.error
include lib.file
include lib.scene
include lib.app
include examples.balls
val main : {} =
  try fail { run_app { start = ({ red = 0.5f32, green = 0.4f32 } : sizes), view = balls, step = step } "Balls" 640u64 480u64 fail }
  with e { print_str (error_name e); print "\n" }
