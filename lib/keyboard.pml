// The letters of a keyboard for X11 and Wayland: the server gives the number of a key and the symbols that it may have.
include lib.bool
include lib.option
include lib.list
include lib.uint8
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.string
include lib.chars
include lib.utf8
include lib.text
include lib.event
include lib.unicode
include lib.keysyms

//// Symbols /////////////////////////////////////////////////////////////////

// The letter of a symbol, or 0.
val letter_of : uint64 ⇒ uint64 = fun s {
  if s =? 0u64 { 0u64 } else {
  if (32u64 ≤ s && s < 127u64) || (160u64 ≤ s && s < 256u64) { s } else {
  if 16777216u64 ≤ s { s - 16777216u64 } else {
    let p = concat (" " :: decimal s :: " " :: []); let i = find keysyms 0u64 p;
    if i < length keysyms { read_number 10u64 keysyms (i + length p) } else { 0u64 } } } } }
// The symbol with this name, or 0. There are also names such as U20AC and 0x10020ac.
val symbol_of : str ⇒ uint64 = fun s {
  let p = concat ("\n" :: s :: " " :: []); let i = find keysyms 0u64 p;
  if i < length keysyms { read_number 10u64 keysyms (i + length p) } else {
  if at s 0u64 =?₈ 'U' && 4u64 < length s { 16777216u64 + read_number 16u64 s 1u64 } else {
  if at s 1u64 =?₈ 'x' { read_number 16u64 s 2u64 } else { 0u64 } } } }

// The special keys, also on the numeric keypad when it does not write digits.
val special_of : uint64 ⇒ option⟨special⟩ = fun s {
  let k = if 65429u64 ≤ s && s ≤ 65439u64 { s + 1000u64 } else { s };
  let f = fun (x:special) { some x };
  if 65470u64 ≤ s && s ≤ 65504u64 { f Function[s - 65469u64] } else {
  if k =? 65361u64 || k =? 66430u64 { f Left } else { if k =? 65362u64 || k =? 66431u64 { f Up } else {
  if k =? 65363u64 || k =? 66432u64 { f Right } else { if k =? 65364u64 || k =? 66433u64 { f Down } else {
  if k =? 65360u64 || k =? 66429u64 { f Home } else { if k =? 65367u64 || k =? 66436u64 { f End } else {
  if k =? 65365u64 || k =? 66434u64 { f Page_up } else { if k =? 65366u64 || k =? 66435u64 { f Page_down } else {
  if k =? 65379u64 || k =? 66438u64 { f Insert } else { if k =? 65535u64 || k =? 66439u64 { f Delete } else {
  if k =? 65293u64 || k =? 65421u64 { f Enter } else { if k =? 65289u64 || k =? 65056u64 { f Tab } else {
  if k =? 65288u64 { f Backspace } else { if k =? 65307u64 { f Escape } else { none } } } } } } } } } } } } } } } }

// The keys that are held, and the locks.
type modifiers = { shift : bool ; lock : bool ; control : bool ; alt : bool ; third : bool ; digits : bool }
val differ : bool ⇒ bool ⇒ bool = fun a b { if a { not b } else { b } }
val is_pad : uint64 ⇒ bool = fun s { 65450u64 ≤ s && s ≤ 65465u64 }
// The symbols of a key are: alone, with shift, with the third level, and with both.
val choose : (uint64 ⇒ uint64) ⇒ modifiers ⇒ uint64 = fun symbol m {
  let low = if m.third && 0u64 < symbol 2u64 { 2u64 } else { 0u64 }; let a = symbol low; let b = symbol (low + 1u64);
  let second = if is_pad b { differ m.digits m.shift } else { if m.lock && letter_of b =? capital (letter_of a) && not (a =? b) { not m.shift } else { m.shift } };
  if second && 0u64 < b { b } else { a } }

//// Accents /////////////////////////////////////////////////////////////////

// The accents that wait for a letter are the symbols from 65104. For each one: its code in Unicode less 768, and the same accent alone.
val close accent_codes : str = "\x00\x01\x02\x03\x04\x06\x07\x08\x0a\x0b\x0c\x27\x28"
val close accents_alone : str = "`´^~¯˘˙¨°˝ˇ¸˛"
val is_accent : uint64 ⇒ bool = fun s { 65104u64 ≤ s && s < 65117u64 }
val rec nth_code : list⟨uint64⟩ ⇒ uint64 ⇒ uint64 = fun l n { case l { [] → 0u64 | x :: l → if n =? 0u64 { x } else { nth_code l (n - 1u64) } } }
// [dead] is the accent that waits, or 0. The accent twice, or with a space, is the accent alone.
type typed = { dead : uint64 ; letter : uint64 }
val type_symbol : uint64 ⇒ uint64 ⇒ typed = fun dead s {
  let n = dead - 65104u64; let alone = fun _ { nth_code (letters accents_alone 0u64 (length accents_alone)) n };
  if is_accent s { if s =? dead { { dead = 0u64, letter = alone {} } } else { { dead = s, letter = 0u64 } } } else {
    let c = letter_of s;
    if dead =? 0u64 || c =? 0u64 { { dead = dead, letter = c } } else {
      let d = compose c (768u64 + u8_to_u64 (at accent_codes n));
      { dead = 0u64, letter = if c =? 32u64 { alone {} } else { if d =? 0u64 { c } else { d } } } } } }

// The key that is pressed, if it is not only an accent that waits or a key to hold. [symbol] gives the symbols of this key.
type pressed = { event : event ; dead : uint64 }
val press_key : (uint64 ⇒ uint64) ⇒ modifiers ⇒ uint64 ⇒ pressed = fun symbol m dead {
  let s = choose symbol m;
  let sent : sort_of_key ⇒ event = fun k { Key[{ key = k, shift = m.shift, command = m.control, alt = m.alt }] };
  case special_of s {
    Some[k] → { event = sent Special[k], dead = 0u64 }
    None    →
      let r = type_symbol dead s; let e : event = if r.letter =? 0u64 { Other } else { sent Letter[r.letter] }; { event = e, dead = r.dead } } }
// The bits of X11, which are the same for Wayland.
val modifiers_of : uint64 ⇒ modifiers = fun n {
  let bit = fun b { u64_shr n b % 2u64 =? 1u64 };
  { shift = bit 0u64, lock = bit 1u64, control = bit 2u64, alt = bit 3u64, digits = bit 4u64, third = bit 7u64 } }

//// The description of a keyboard, in text //////////////////////////////////

// The name of the key number [n]: lines such as "<AD01> = 24;".
val rec #loop key_name : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ str = fun k t i n {
  case k {
    0u64     → ""
    k + 1u64 →
      let a = find t i "<"; let b = find t a ">"; let c = skip (fun c { is_blank c || c =?₈ '=' }) t (b + 1u64);
      if length t ≤ b { "" } else { if read_number 10u64 t c =? n { part_of t a (b + 1u64) } else { key_name k t c n } } } }
// The place after the bracket that begins the list number [group] of symbols. In "[Group1]", no blank follows it.
val rec #loop symbols_at : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k t i end group {
  case k {
    0u64     → end
    k + 1u64 →
      let j = find t i "[" + 1u64;
      if end ≤ j { end } else {
        if is_blank (at t j) { if group =? 0u64 { j } else { symbols_at k t j end (group - 1u64) } } else { symbols_at k t j end group } } } }
val in_symbol : char ⇒ bool = fun c { not (is_blank c || c =?₈ ',' || c =?₈ ']') }
val rec #loop symbol_in : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k t i n {
  case k {
    0u64     → 0u64
    k + 1u64 →
      let a = skip is_blank t i; let b = skip in_symbol t a; let c = skip is_blank t b;
      if n =? 0u64 { symbol_of (part_of t a b) } else { if at t c =?₈ ',' { symbol_in k t (c + 1u64) (n - 1u64) } else { 0u64 } } } }
// The symbols of the key number [n].
val symbols_of : str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun t n group {
  let name = key_name (sized 1000u64) t (find t 0u64 "xkb_keycodes") n;
  let i = find t (find t 0u64 "xkb_symbols") name;
  if str_equal name "" || length t ≤ i { fun _ { 0u64 } } else {
    let end = find t i "};"; let a = symbols_at (sized 20u64) t i end group;
    let a = if a =? end { symbols_at (sized 20u64) t i end 0u64 } else { a };
    fun k { if a =? end { 0u64 } else { symbol_in (sized 8u64) t a k } } } }
