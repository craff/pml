// A picture as a file of the format PNG. Nothing is compressed.
include lib.bool
include lib.list
include lib.uint64
include lib.uint64_rec
include lib.uint8
include lib.array
include lib.string
include lib.chars
include lib.picture

// The numbers have their highest byte first.
val be32_text : uint64 ⇒ str = fun n { array_init 0u64 3u64 (fun i { u8_of_u64 (u64_shr n (24u64 - 8u64 * i)) }) }

//// The two sums ////////////////////////////////////////////////////////////

// The rest of a division of polynomials on two elements: the one of a byte, and then the one of a text.
val rec #loop crc_bits : ∀o, sized64⟨o⟩ ⇒ uint64 ⇒ uint64 = fun k n {
  case k { 0u64 → n | k + 1u64 → crc_bits k (if n % 2u64 =? 1u64 { u64_xor 3988292384u64 (u64_shr n 1u64) } else { u64_shr n 1u64 }) } }
type sums = array⟨uint64,uint64⟩
val crc_table : lazy⟨sums⟩ = lazy { array_init 0u64 255u64 (fun n { crc_bits (sized 8u64) n }) }
val rec #loop crc_from : ∀o, sized64⟨o⟩ ⇒ sums ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k table t i n {
  case k { 0u64 → n | k + 1u64 →
    let j = u64_and (u64_xor n (u8_to_u64 (at t i))) 255u64; crc_from k table t (i + 1u64) (u64_xor (if inside table j { array_get table j } else { 0u64 }) (u64_shr n 8u64)) } }
val crc32 : str ⇒ uint64 = fun t { u64_xor 4294967295u64 (crc_from (sized (length t)) (force crc_table) t 0u64 4294967295u64) }
val rec #loop adler_from : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ uint64 ⇒ uint64 ⇒ uint64 = fun k t i a b {
  case k { 0u64 → 65536u64 * b + a | k + 1u64 → let a = (a + u8_to_u64 (at t i)) % 65521u64; adler_from k t (i + 1u64) a ((b + a) % 65521u64) } }
val adler32 : str ⇒ uint64 = fun t { adler_from (sized (length t)) t 0u64 1u64 0u64 }

//// The file ////////////////////////////////////////////////////////////////

val chunk : str ⇒ str ⇒ str = fun name body { let t = concat (name :: body :: []); concat (be32_text (length body) :: t :: be32_text (crc32 t) :: []) }
// Each line begins with 0: it is not a difference with another one.
val rgb_lines : picture ⇒ str = fun p {
  let line = 3u64 * p.width + 1u64; let n = line * p.height;
  if n =? 0u64 { "" } else {
    array_init 0u64 (n - 1u64) (fun i {
      if 0u64 < line { let x = i % line; if x =? 0u64 { 0u8 } else { let k = x - 1u64; at p.bytes (4u64 * (i / line * p.width + k / 3u64) + 2u64 - k % 3u64) } } else { 0u8 } }) } }
// Blocks of 65535 bytes at most, with their size and its complement, the lowest byte first.
val rec blocks : ∀o, sized64⟨o⟩ ⇒ str ⇒ uint64 ⇒ list⟨str⟩ = fun k t i {
  let left = length t - i; let is_last = left ≤ 65535u64; let n = if is_last { left } else { 65535u64 };
  let head : str = array_init 0u64 4u64 (fun j {
    if j =? 0u64 { if is_last { 1u8 } else { 0u8 } } else { let m = if j ≤ 2u64 { n } else { 65535u64 - n }; u8_of_u64 (if j % 2u64 =? 1u64 { m } else { u64_shr m 8u64 }) } });
  let body : str = if n =? 0u64 { "" } else { array_init 0u64 (n - 1u64) (fun j { at t (i + j) }) };
  case k { 0u64 → head :: body :: [] | k + 1u64 → if is_last { head :: body :: [] } else { head :: body :: blocks k t (i + n) } } }
val png : picture ⇒ str = fun p {
  let t = rgb_lines p; let size = concat (be32_text p.width :: be32_text p.height :: "\x08\x02\x00\x00\x00" :: []);
  let data = concat ("\x78\x01" :: app (blocks (sized (length t)) t 0u64) (be32_text (adler32 t) :: []));
  concat ("\x89PNG\r\n\x1a\n" :: chunk "IHDR" size :: chunk "IDAT" data :: chunk "IEND" "" :: []) }
