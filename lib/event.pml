// What the user does in a window.
include lib.uint64

// A pixel of the window. If the mouse is on the left of the window or above it, this is an opposite modulo 2^64.
type place = { x : uint64 ; y : uint64 }
// The buttons are 1 for the left one, 2 for the middle and 3 for the right.
type mouse = { place : place ; button : uint64 }
// [Key] has the number of the key for X11. The program must draw the window after [Draw] and [Size].
type event = [ Key of uint64 ; Move of place ; Press of mouse ; Release of mouse ; Draw
             ; Size of { width : uint64 ; height : uint64 } ; Close ; Other ]
