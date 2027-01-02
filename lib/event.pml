// What the user does in a window.
include lib.bool
include lib.uint64
include lib.string

// A pixel of the window. If the mouse is on the left of the window or above it, this is an opposite modulo 2^64.
type place = { x : uint64 ; y : uint64 }
// The buttons are 1 for the left one, 2 for the middle and 3 for the right. The wheel is 4 up and 5 down: it is pressed, but never released.
type mouse = { place : place ; button : uint64 }
// A key is special or writes a letter of Unicode.
type special = [ Left ; Right ; Up ; Down ; Home ; End ; Page_up ; Page_down ; Enter ; Tab ; Backspace ; Delete ; Insert ; Escape
               ; Function of uint64 ]
type sort_of_key = [ Special of special ; Letter of uint64 ]
// [command] says if the key of the shortcuts is held: Control, or Command on macOS. Then the letter is not for a text.
type key = { key : sort_of_key ; shift : bool ; command : bool ; alt : bool }
// The program must draw the window after [Draw] and [Size]. [Paste] is the text of the clipboard, when the user wants it.
type event = [ Key of key ; Move of place ; Press of mouse ; Release of mouse ; Draw
             ; Size of { width : uint64 ; height : uint64 } ; Close ; Paste of str ; Other ]
