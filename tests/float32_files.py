#!/usr/bin/env python3
"""Write lib/float32_*.pml from the same files for float64: only the names and the constants change.
With --check, only verify that they are up to date. Run from the root of the repository."""
import re, sys

FILES = ['parts', 'exact', 'sum', 'sums', 'products']
WORDS = [('f64_to_bits x', 'u32_to_u64 (f32_to_bits x)'),
         ('f64_of_bits (b + 9223372036854775808u64)', 'f32_of_bits (u32_of_u64 (b + 2147483648u64))'),
         ('f64_of_bits b', 'f32_of_bits (u32_of_u64 b)'),
         ('include lib.float64\n', 'include lib.uint32\ninclude lib.float32\n'),
         ('9223372036854775808u64', '2147483648u64'),                    # 2^63, 2^31
         ('9007199254740992u64', '16777216u64'),                         # 2^53, 2^24
         ('9007199254740991u64', '16777215u64'),
         ('4503599627370496u64', '8388608u64'),                          # 2^52, 2^23
         ('4503599627370495u64', '8388607u64'),
         ('52u64', '23u64'), ('2047u64', '255u64'), ('2045u64', '253u64'), ('1074', '149'),
         ('2^53', '2^24'), ('2^-53', '2^-24'), ('e ≤ 2045', 'e ≤ 253'), ('is 2046', 'is 254'), ('float64', 'float32'), ('f64_', 'f32_'), ('0f64', '0f32')]
NAMES = r'\b(\w*(?:parts|largest|last|number|finite|mantissa|exponent|bounds|half|eight|double|fits|fits_over|sum|format|rounding|result|fits|family|state|error|value|unit|bits|fraction|unit_pos|product))64\b'

def convert(s):
  for a, b in WORDS: s = s.replace(a, b)
  s = re.sub(NAMES, r'\g<1>32', s)
  return re.sub(r'([+*/≤<?-])ᶠ', r'\1ᶠ₃₂', s)

ok = True
for f in FILES:
  new = convert(open(f'lib/float64_{f}.pml').read()); name = f'lib/float32_{f}.pml'
  if sys.argv[1:] == ['--check']:
    if open(name).read() != new: print(name, 'is not up to date'); ok = False
  else: open(name, 'w').write(new)
sys.exit(not ok)
