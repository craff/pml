# Graphical toolkit

A design, before the code. **Decided** comes from the author, **proposed** waits for his answer.

The first program is PMLSurf: draw algebraic surfaces, as
[CamlSurf](https://github.com/craff/CamlSurf), with a graphical interface to write the polynomials.

## Decided

- A new toolkit, and not the interface of an existing one.
- Windows, macOS, Linux with X11 and Linux with Wayland, from the beginning, and each one natively.
- The picture on the screen can be read back, to save an image or a video.
- With proofs from the beginning: for PMLSurf, the file and the interface always correspond.
- It should run later in a browser, so nothing must prevent it (PROJECT.md, section 8).

## 1. The layers

```
program        a document, what is shown, what each action does      PML, proved
toolkit        layout, focus, text fields, drawing in triangles      PML, proved little by little
window         a window, the events, the clipboard                   PML, one file for each system
drawing        triangles and shaders on the graphics card            PML, above the driver
```

The two last layers are the only ones that know the system.

**Where it is** (January 2027): `lib/window.pml` (the four systems), `lib/shader.pml` and `lib/scene.pml`, `lib/font.pml` and
`lib/drawing.pml`, `lib/control.pml`, `lib/field.pml` and `lib/app.pml`. The toolkit is in the library of PML, and each step is
finished on the four systems before the next one (both decided by the author).

**Decided**: an object of the interface is a small machine, with a state that is not in the document. So a button goes down without
any change of the document, and its effect can be proved: the message is sent if and only if the button is released where it was
pressed, and `step` says what the message does. See `button_law` in `lib/control.pml` and `reset_law` in `examples/window.pml`.
**Decided**: a key is special or gives a letter of Unicode.

## 2. A program is three things

The document is a value. The screen is a function of it, and an action is a function from a document to a
document. This example is accepted by PML today, with its proof:

```
// What is on the screen. The values of type m are the messages of the user.
type rec view⟨m⟩ = [ Text of str ; Button of { label : str ; press : m }
                   ; Number of { value : uint64 ; change : uint64 ⇒ m } ; Row of list⟨view⟨m⟩⟩ ]
// A program: a document, what is shown, and what each message does.
type app⟨d,m⟩ = { init : d ; view : d ⇒ view⟨m⟩ ; step : m ⇒ d ⇒ d }

// The polynomial a x + b.
type poly = { a : uint64 ; b : uint64 }
type message = [ Set_a of uint64 ; Set_b of uint64 ; Clear ]
val step : message ⇒ poly ⇒ poly = fun m p {
  case m { Set_a[n] → { a = n, b = p.b } | Set_b[n] → { a = p.a, b = n } | Clear → { a = 0u64, b = 0u64 } } }
val editor : app⟨poly,message⟩ =
  { init = { a = 1u64, b = 0u64 }
  , step = step
  , view = fun p { Row[Number[{ value = p.a, change = fun n { Set_a[n] } }]
      :: Number[{ value = p.b, change = fun n { Set_b[n] } }]
      :: Button[{ label = "clear", press = Clear }] :: []] } }

// Reading the screen gives the document: what is shown is never wrong.
val number : view⟨message⟩ ⇒ uint64 = fun v {
  case v { Number[u] → u.value | Text[_] → 0u64 | Button[_] → 0u64 | Row[_] → 0u64 } }
val read : view⟨message⟩ ⇒ poly = fun v {
  let zero = { a = 0u64, b = 0u64 };
  case v {
    Row[l] → case l { [] → zero | x :: l → case l { [] → zero | y :: _ → { a = number x, b = number y } } }
    Text[_] → zero | Button[_] → zero | Number[_] → zero } }
val faithful : ∀p∈poly, read (editor.view p) ≡ { a = p.a, b = p.b } = fun p { qed }
```

If the two fields are exchanged in `read`, the proof is refused.

For PMLSurf, the statement is the same with two more functions, for the file:

- `parse (print d) ≡ Some[d]`: nothing is lost when the file is written and read again;
- `read (view d) ≡ d`: the interface shows what is in the document;
- `valid (step m d)` when `valid d`: no action breaks the document.

Together they say that the file and the interface correspond.

**Proposed**: a field that is being typed, such as `x^2 +`, is not a polynomial yet. So the document contains the
text of the field *and* the last correct polynomial. The surface shows the second one.

## 3. Drawing only what changed

`view` builds everything again at each action. This is cheap for an interface (some thousands of blocks, in
the minor heap), and the picture of a surface does not go through it: the canvas is one element, that the
program draws with its own shaders.

**Proposed**: begin without any optimisation, and measure. Then keep the layout of a part whose document did not
change: the equality of addresses is enough.

## 4. The window

**Proposed**, from an idea of the author: no C library, only what the system gives.

| System | What we talk to | C code between |
|---|---|---|
| Wayland | a socket, with messages in bytes | none |
| X11 | a socket, with messages in bytes | none |
| Windows | a socket, or the queue of the completion port | a thread that owns the window |
| macOS | a socket | the first thread, which owns the window |

- Wayland and X11 use the sockets and the parsers of bytes of PMLHttp. This is the best place for the proofs:
  a message has the right size, and an answer that is too short is not read after its end.
- **On Windows and macOS, C never calls PML** (idea of the author). The functions that the system calls only
  write the event on a socket, and PML reads it. In the other direction, PML sends requests: change the title,
  show these pixels. So the four systems look the same: a small server of windows, which exists already on
  Linux, and that we write in C on the two others.
- This server has its own thread. While a window is moved or resized, Windows and macOS keep the thread for them:
  PML goes on, and draws the new size.
- Some answers are needed at once, such as "is this point on the title bar?". PML gives the rule before, as data
  (the rectangles, the smallest size). To close a window, the server says no, and sends the question.
- The server never waits for PML: if the socket is full, it keeps the events, and only the last move of the mouse.
- For the tests, the server is replaced by a file of events. For the proofs, a program is a function of what
  it reads, as in PROJECT.md, section 2.
- What we lose is what a library already knows: input methods, clipboard, drag and drop, several screens, and the
  borders of the windows, which GNOME does not draw under Wayland. Each one is some work for each system.

**The messages are a subset of Wayland** (idea of the author; proposed: with two differences). There is nothing
to translate under Wayland, and the other systems get a server that understands the same messages: in PML for X11,
in C for Windows and macOS, in JavaScript for the browser.

What we take: a surface, a buffer that is attached to it and shown by `commit`, `configure` for a new size, `frame`
for the right moment to draw, the mouse, the wheel, the request to close. The protocols are given in XML, with the
types of all the messages: the types and the readers in PML can be made from it.

What does not fit:
- **The keyboard.** Wayland sends a number, and a description of the whole keyboard to read it. The other systems
  give the letter. Our message has the key and the text. Under Wayland, the translation is in PML.
- **What is shared.** Wayland sends file descriptors on its socket, for the pixels and the clipboard. Windows
  and the browser do not have them. Our message has the number of a buffer, and each system shares it in its way.
- The borders of the window: drawn by the system on Windows and macOS, by the toolkit under GNOME. One message says
  who does it.

**In the browser**
- The page is the server: a surface is a canvas, `frame` is `requestAnimationFrame`, `configure` is the new size of
  the page. The program runs in a worker, and waits for the messages in a shared memory. There are no sockets, so
  the network goes through the page too.
- **Before WebAssembly**: the program runs on the machine, and PMLHttp gives a page that is the server of
  windows, with a WebSocket between them. The same program is then in a browser without any change of the compiler, and
  the two projects are used together. Sending the pixels is good enough on one machine. On a network,
  the messages must describe the drawing (rectangles, texts) and not the pixels.

**The drawing comes in two steps.**
1. Without the graphics card: the program fills an array of pixels, and gives it to the system. This is enough
   for the controls, for the tests, and for the first triangle.
2. With the card, for the surfaces. The driver is C code of the system, and nothing avoids it. Under Wayland,
   the picture goes from Vulkan to the server by a file descriptor (`linux-dmabuf`), without `libwayland`.

**Open**: which functions of the card? The systems give Vulkan (Linux, Windows) and Metal (macOS), with two
languages of shaders. WebGPU is only one, also in the browser, but it is a large library. Later, a shader could
be a function of PML, compiled for the card.

**Reading the picture back.** Without the card, it is the array. With the card, a copy from the card to an array.
A video is a sequence of pictures sent to a program such as `ffmpeg` by a pipe.

## 5. Text

This is the most difficult part: fonts, forms of the letters, from right to left, input methods.

**Proposed**
- First: one font inside the program, the letters drawn in a texture, and no shaping. This is enough for
  polynomials.
- Then: HarfBuzz and FreeType, by the interface with C.

## 6. How it is tested

- Without a window: `view` and `step` are functions, so most of the tests are ordinary programs.
- With a window: the continuous integration takes a picture on each system, and compares it to the
  expected one. The card is simulated. X11 (Xvfb) and Wayland (Weston) also run in my workspace.
- By a person: the speed on a real card, the mouse, several screens, high resolution.

## 7. The first slice

1. A window with a triangle on the four systems, and an event to close it.
2. A rectangle, a text, and a button that changes a number.
3. The editor of section 2, with its proof.
4. A surface in a canvas, next to the fields of its polynomial.

## Questions

1. The card: Vulkan and Metal, or WebGPU? It can wait for the end of step 1 of section 4.
2. Do the controls look like the ones of the system, or are they the same everywhere? Proposed: the same
   everywhere.
3. Blind users: must a program that reads the interface aloud (NVDA, VoiceOver, Orca) work? Proposed: not now,
   but each element of `view` says what it is and has a text, so that it stays possible.
4. Does the interface write the file as the user wrote it, with his comments and his spaces? "Correspond" then
   means more than the equality of the documents.
5. Does the toolkit start inside PMLSurf, and leave it when a second program uses it?
