# Graphical toolkit

A design, before the code. **Decided** comes from the author, **proposed** waits for his answer.

The first program is PMLSurf: draw algebraic surfaces, as
[CamlSurf](https://github.com/craff/CamlSurf), with a graphical interface to write the polynomials.

## Decided

- A new toolkit, and not the interface of an existing one.
- Windows, macOS, Linux with X11 and Linux with Wayland, from the beginning, and each one natively.
- With proofs from the beginning: for PMLSurf, the file and the interface always correspond.
- It should run later in a browser, so nothing must prevent it (PROJECT.md, section 8).

## 1. The layers

```
program        a document, what is shown, what each action does      PML, proved
toolkit        layout, focus, text fields, drawing in triangles      PML, proved little by little
window         a window, the events, the clipboard                   C
drawing        triangles and shaders on the graphics card            C
```

The two C layers are the only ones that know the system. They are called with
[C_INTERFACE.md](C_INTERFACE.md).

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

## 4. The window and the graphics card

Choices, from what I know: to check with the first triangle.

| Window | For | Against |
|---|---|---|
| SDL 3 | the four systems, X11 and Wayland apart, input methods, a queue of events: C never calls PML | a library to install or to link |
| GLFW | small | calls PML for the events, less for text |
| Each system by hand | nothing to install | four programs to write; Windows and macOS call PML |

| Drawing | For | Against |
|---|---|---|
| WebGPU (wgpu or Dawn) | one language of shaders, the same in the browser, Metal, Direct3D and Vulkan behind | a large library, still young |
| SDL 3 | comes with the window | three formats of shaders, not in the browser |
| OpenGL | known, CamlSurf uses it | deprecated on macOS |
| Vulkan | everywhere, except macOS without a translation | long to write, not in the browser |

**Proposed**: SDL 3 for the window and WebGPU for the drawing. The toolkit only sees a small interface (open,
next event, draw these triangles), so both can be replaced by PML later. X11 and Wayland are protocols on a
socket, so they are the first candidates.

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

1. SDL 3 and WebGPU for the two C layers?
2. Do the controls look like the ones of the system, or are they the same everywhere? Proposed: the same
   everywhere.
3. Must the programs be usable with a screen reader? This decides whether `view` also says what each element
   means, and it is much easier from the beginning.
4. Does the interface write the file as the user wrote it, with his comments and his spaces? "Correspond" then
   means more than the equality of the documents.
5. Does the toolkit start inside PMLSurf, and leave it when a second program uses it?
