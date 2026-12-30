#!/usr/bin/env python3
"""Wrong versions of the proofs of the library: each of them must be refused.

Usage: tests/wrong_proofs.py, from the root of the repository. A version is a file, a name, a
text which is only once in this file, and what replaces it."""
import os, subprocess, sys

VERSIONS = [
    ("lib/matrix.pml", 'par_rows: the depth does not decrease',
     'par_rows al e n m {} j0 f k i1',
     'par_rows al d n m {} j0 f k i1'),
    ("lib/matrix.pml", 'nat_mono: the bound is too large',
     'm ≤ₙ (b +ₙ m) -ₙ a =',
     'S[m] ≤ₙ (b +ₙ m) -ₙ a ='),
    ("lib/matrix.pml", 'nat_mono: no hypothesis',
     'val rec nat_mono : ∀a b m∈nat, a ≤ₙ b ⇒',
     'val rec nat_mono : ∀a b m∈nat, a ≤ₙ a ⇒'),
    ("lib/matrix.pml", 'mul_smaller: the product may overflow',
     '(n * w) / w ≡ n ⇒ to_nat (i * w)',
     'n ≡ n ⇒ to_nat (i * w)'),
    ("lib/matrix.pml", 'mul_smaller: contradiction',
     'use sub_nat (k * w) w {}; use add_minus_same a b; qed',
     'use sub_nat (k * w) w {}; use add_minus_same a b; ✂'),
    ("lib/matrix.pml", 'mul_smaller: contradiction in the first case',
     'use to_nat_inj n i {}; use mul_nat n w {}; qed',
     'use to_nat_inj n i {}; use mul_nat n w {}; ✂'),
    ("lib/matrix.pml", 'mul_smaller: the recursive call does not decrease',
     'use mul_smaller d k n w {} {};',
     'use mul_smaller S[d] i n w {} {};'),
    ("lib/matrix.pml", 'row_leq: the other order',
     '⇒ row_start m i ≤ row_start m k =',
     '⇒ row_start m k ≤ row_start m i ='),
    ("lib/matrix.pml", 'row_leq: contradiction',
     'use leq_nat (row_start m i) (row_start m k); qed',
     'use leq_nat (row_start m i) (row_start m k); ✂'),
    ("lib/matrix.pml", 'cell_leq: strict inequality',
     'cell_index m i j ≤ cell_index m k m) =',
     'cell_index m i j < cell_index m k m) ='),
    ("lib/matrix.pml", 'cell_leq: any column',
     'i ≤ k ⇒ k ≤ n ⇒ j ≤ m ⇒\n    (row_start m i ≤',
     'i ≤ k ⇒ k ≤ n ⇒ j ≤ j ⇒\n    (row_start m i ≤'),
    ("lib/matrix.pml", 'cell_leq: the sum may overflow',
     'type shape⟨n:τ,m:τ⟩ = (({} | (0u64 < m + 1u64) ≡ true) | (n * (m + 1u64)) / (m + 1u64) ≡ n)\n  | (n * (m + 1u64) ≤ n * (m + 1u64) + m) ≡ true',
     'type shape⟨n:τ,m:τ⟩ = (({} | (0u64 < m + 1u64) ≡ true) | (n * (m + 1u64)) / (m + 1u64) ≡ n)'),
    ("lib/matrix.pml", 'matrix_get: any column',
     'matrix⟨a,n,m⟩ ⇒ upto⟨n⟩ ⇒ upto⟨m⟩ ⇒ a = fun',
     'matrix⟨a,n,m⟩ ⇒ upto⟨n⟩ ⇒ uint64 ⇒ a = fun'),
    ("lib/matrix.pml", 'matrix_get: the next cell',
     'let p = cell_index m i j; use inside_law t p; use zero_leq64 p;\n  array_get',
     'let p = cell_index m i j + 1u64; use inside_law t p; use zero_leq64 p;\n  array_get'),
    ("lib/matrix.pml", 'split_rows: the second part may be empty',
     'i0 ≤ c ⇒ c < i1 ⇒ i1 ≤ n ⇒\n    split',
     'i0 ≤ c ⇒ c ≤ i1 ⇒ i1 ≤ n ⇒\n    split'),
    ("lib/matrix.pml", 'split_rows: contradiction',
     'use leq_trans64 s (cell_index m k m) (cell_index m i1 m) {} {};\n    qed',
     'use leq_trans64 s (cell_index m k m) (cell_index m i1 m) {} {};\n    ✂'),
    ("lib/two_sum.pml", 'the largest mantissa is odd',
     'double : S[b] ≡ h +ₙ h',
     'double : b ≡ h +ₙ h'),
    ("lib/two_sum.pml", 'Fast2Sum: no order',
     '    abs y ≤ₙ abs x ⇒ rounding⟨b,emax,s,x + y⟩ ⇒ number⟨b,emax,s - x⟩ = fun f emax x y s nx ny h near',
     '    rounding⟨b,emax,s,x + y⟩ ⇒ number⟨b,emax,s - x⟩ = fun f emax x y s nx ny near'),
    ("lib/two_sum.pml", 'the overflow is ignored',
     'bound : abs t +ₙ abs t ≤ₙ (b +ₙ S[b]) *ₙ pow2 emax }',
     'bound : abs t +ₙ abs t ≤ₙ ((b +ₙ S[b]) +ₙ b) *ₙ pow2 emax }'),
    ("lib/two_sum.pml", '2Sum: wrong right part',
     '  right : number⟨b,emax,y - v⟩',
     '  right : number⟨b,emax,y + v⟩'),
    ("lib/two_sum.pml", '2Sum: wrong sign of the error',
     'total : (x - (s - v)) + (y - v) ≡ (x + y) - s }',
     'total : (x - (s - v)) + (y - v) ≡ s - (x + y) }'),
    ("lib/float64_sum.pml", '2Sum: the second operation may overflow',
     '    f64_finite ((x +ᶠ y) -ᶠ x) ⇒\n', ''),
    ("lib/matrix_laws.pml", 'new_cell: the row and the column are exchanged',
     'if j0 ≤ j { f i j x } else { x } } else { x } }',
     'if j0 ≤ j { f j i x } else { x } } else { x } }'),
    ("lib/matrix_laws.pml", 'par_rows_law: the last row does not change',
     '≡ new_cell i1 j0 f i j (array_get t (cell_index m i j)) =',
     '≡ new_cell i0 j0 f i j (array_get t (cell_index m i j)) ='),
    ("lib/lu.pml", 'lu_tasks: not the same matrix',
     'lu d n t ≡ lu e n t =', 'lu d n t ≡ t ='),
    ("lib/relative_error.pml", 'addition_error: twice more precise',
     '    S[b] *ₙ abs (s - t) ≤ₙ abs t =', '    (S[b] +ₙ S[b]) *ₙ abs (s - t) ≤ₙ abs t ='),
    ("lib/sum_error.pml", 'sum_step: the number of additions does not change',
     'sum_state⟨b,S[m],r,t + x', 'sum_state⟨b,m,r,t + x'),
    ("lib/float64_sums.pml", 'f64_sum_error: twice more precise',
     '≤ₙ S[to_nat n] *ₙ absolute_sum n x =', '≤ₙ absolute_sum n x ='),
    ("lib/float64_sums.pml", 'f64_sum2_error: the error of a simple sum is forgotten',
     'main : S[largest64 {}] *ₙ abs (r - t) ≤ₙ abs t +ₙ S[S[largest64 {}]] *ₙ e',
     'main : S[largest64 {}] *ₙ abs (r - t) ≤ₙ S[S[largest64 {}]] *ₙ e'),
    ("lib/float64_products.pml", 'f64_mul_error: no error for the smallest numbers',
     '      ≤ₙ abs (f64_value x * f64_value y) +ₙ bits64 {} *ₙ unit64 {} = fun x y h {',
     '      ≤ₙ abs (f64_value x * f64_value y) = fun x y h {'),
    ("lib/float64_products.pml", 'dot product: the sum has no error',
     'main : bits64 {} *ₙ abs (s * unit64 {} - t) ≤ₙ m *ₙ (q +ₙ r) +ₙ (q +ₙ m *ₙ (bits64 {} *ₙ unit64 {}))',
     'main : bits64 {} *ₙ abs (s * unit64 {} - t) ≤ₙ q +ₙ m *ₙ (bits64 {} *ₙ unit64 {})'),
    ("lib/matrix_vector.pml", 'par_init_law: another element',
     'vector_get n (par_init n size f) i ≡ f i = fun n size f i {',
     'vector_get n (par_init n size f) i ≡ f 0u64 = fun n size f i {'),
    ("lib/lu_cells.pml", 'lu_cells: the factors are not divided',
     'i j (sized j) {} /ᶠ get_cell n (lu d n t) j j }\n       else', 'i j (sized j) {} }\n       else'),
    ("lib/lu_cells.pml", 'lu_cells: one product is missing in the upper part',
     'else { reduced n (get_cell n t) (get_cell n (lu d n t)) i j (sized i) {} }) = fun d n t i j {',
     'else { reduced n (get_cell n t) (get_cell n (lu d n t)) i j (sized 0u64) {} }) = fun d n t i j {'),
    ("lib/lu_error.pml", 'the subtractions have no error',
     '             ≤ₙ m *ₙ (abs a *ₙ unit64 {} +ₙ (q +ₙ r)) +ₙ (q +ₙ m *ₙ (bits64 {} *ₙ unit64 {}))\n  ; second',
     '             ≤ₙ q +ₙ m *ₙ (bits64 {} *ₙ unit64 {})\n  ; second'),
    ("lib/lu_error.pml", 'the division has no error',
     '                +ₙ (((abs a *ₙ unit64 {} +ₙ (q +ₙ r)) +ₙ s) +ₙ bits64 {} *ₙ abs d)\n', ''),
    ("lib/lu_error.pml", 'a number may be divided by 0',
     '⇒ 1 ≤ₙ abs (f64_value y) = fun x y h1 h2 {', '⇒ 2 ≤ₙ abs (f64_value y) = fun x y h1 h2 {'),
]

failed = False
for file, name, old, new in VERSIONS:
    with open(file) as f:
        source = f.read()
    test = file[:-4] + "_wrong.pml"
    try:
        if source.count(old) != 1:
            print(f"NOT FOUND: {file}, {name}"); failed = True; continue
        with open(test, "w") as f:
            f.write(source.replace(old, new))
        r = subprocess.run(["dune", "exec", "--", "pml", "--quiet", test], capture_output=True, text=True)
        if r.returncode == 0:
            print(f"ACCEPTED: {file}, {name}"); failed = True
        elif "[ERR]" not in r.stdout + r.stderr:
            print(f"FAILED: {file}, {name}\n{r.stderr}"); failed = True
    finally:
        for ext in (".pml", ".pmi", ".mem"):
            if os.path.exists(test[:-4] + ext):
                os.remove(test[:-4] + ext)
sys.exit(failed)
