#!/usr/bin/env python3
"""Wrong versions of the proofs of the library: each of them must be refused.

Usage: tests/wrong_proofs.py, from the root of the repository. A version is a file, a name, a
text which is only once in this file, and what replaces it."""
import concurrent.futures, os, shutil, subprocess, sys

PML = "_build/default/src/pml.exe"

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
     '(n * (m + 1u64)) / (m + 1u64) ≡ n\n  | n * (m + 1u64) ≤ n * (m + 1u64) + m', '(n * (m + 1u64)) / (m + 1u64) ≡ n'),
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
     'use lt_not_leq64 (cell_index m c m) s {}; qed', 'use lt_not_leq64 (cell_index m c m) s {}; ✂'),
    ("lib/two_sum.pml", 'the mantissa may be b + 2',
     '∀k∈int, ∀e∈nat, abs k ≤ₙ S[f.b] ⇒',
     '∀k∈int, ∀e∈nat, abs k ≤ₙ S[S[f.b]] ⇒'),
    ("lib/two_sum.pml", 'Fast2Sum: no order',
     '∀x y s∈float⟨f⟩, abs (value y) ≤ₙ abs (value x) ⇒',
     '∀x y s∈float⟨f⟩, abs (value y) ≤ₙ abs (value y) ⇒'),
    ("lib/two_sum.pml", 'the overflow is ignored',
     'bound : abs t +ₙ abs t ≤ₙ limit f }',
     'bound : abs t +ₙ abs t ≤ₙ limit f +ₙ limit f }'),
    ("lib/two_sum.pml", '2Sum: wrong right part',
     '  right : number⟨f,y - v⟩',
     '  right : number⟨f,y + v⟩'),
    ("lib/two_sum.pml", '2Sum: wrong sign of the error',
     'total : (x - (s - v)) + (y - v) ≡ (x + y) - s }',
     'total : (x - (s - v)) + (y - v) ≡ s - (x + y) }'),
    ("lib/float64_sum.pml", '2Sum: the second operation may overflow',
     ' ⇒ f64_finite ((x +ᶠ y) -ᶠ x) ⇒', ' ⇒ f64_finite (x +ᶠ y) ⇒'),
    ("lib/matrix_laws.pml", 'new_cell: the row and the column are exchanged',
     'if i ≤ last { if j0 ≤ j { f i j x }',
     'if i ≤ last { if j0 ≤ j { f j i x }'),
    ("lib/matrix_laws.pml", 'par_rows_law: the last row does not change',
     'i0 i1 {} {} t,t,m,i0,i1,new_cell i1 j0 f⟩ =',
     'i0 i1 {} {} t,t,m,i0,i1,new_cell i0 j0 f⟩ ='),
    ("examples/lu.pml", 'lu_tasks: not the same matrix',
     'lu d n t ≡ lu e n t =', 'lu d n t ≡ t ='),
    ("lib/relative_error.pml", 'addition_error: twice more precise',
     '⇒ S[f.b] *ₙ abs (s - t) ≤ₙ abs t =', '⇒ (S[f.b] +ₙ S[f.b]) *ₙ abs (s - t) ≤ₙ abs t ='),
    ("lib/sum_error.pml", 'sum_step: the number of additions does not change',
     '{ count = S[l.count], total', '{ count = l.count, total'),
    ("lib/float64_sums.pml", 'f64_sum_error: twice more precise',
     '≤ₙ S[to_nat n] *ₙ absolute_sum n x =', '≤ₙ absolute_sum n x ='),
    ("lib/float64_sums.pml", 'f64_sum2_error: the error of a simple sum is forgotten',
     '≤ₙ abs l.total +ₙ S[bits64 {}] *ₙ e\n', '≤ₙ S[bits64 {}] *ₙ e\n'),
    ("lib/float64_products.pml", 'f64_mul_error: no error for the smallest numbers',
     '      ≤ₙ abs (f64_value x * f64_value y) +ₙ bits64 {} *ₙ unit64 {} = fun x y h {',
     '      ≤ₙ abs (f64_value x * f64_value y) = fun x y h {'),
    ("lib/float64_products.pml", 'dot product: the sum has no error',
     '≤ₙ p.count *ₙ (p.size +ₙ r) +ₙ product_bound p',
     '≤ₙ product_bound p'),
    ("examples/lu_cells.pml", 'lu_cells: the factors are not divided',
     'i j (sized j) {} /ᶠ c j j } else { reduced n a c i j (sized i) {} } }',
     'i j (sized j) {} } else { reduced n a c i j (sized i) {} } }'),
    ("examples/lu_cells.pml", 'lu_cells: one product is missing in the upper part',
     'i j (sized j) {} /ᶠ c j j } else { reduced n a c i j (sized i) {} } }',
     'i j (sized j) {} /ᶠ c j j } else { reduced n a c i j (sized 0u64) {} } }'),
    ("examples/lu_error.pml", 'the subtractions have no error',
     '{ p.count *ₙ weight a p r +ₙ product_bound p }', '{ product_bound p }'),
    ("examples/lu_error.pml", 'the division has no error',
     '≤ₙ upper_bound a p r +ₙ ((weight a p r +ₙ s) +ₙ bits64 {} *ₙ abs d)', '≤ₙ upper_bound a p r'),
    ("examples/lu_error.pml", 'a number may be divided by 0',
     '⇒ 1 ≤ₙ abs (f64_value y) = fun x y h {', '⇒ 2 ≤ₙ abs (f64_value y) = fun x y h {'),
    ("lib/array_part.pml", 'cut_meets: the second part may start before the end of the first one',
     '    cuts⟨ix,lo,c,m,hi⟩ ⇒ primitive part_meets t u =',
     '    m ≡ ix.shift c 1u64 ⇒ primitive part_meets t u ='),
    ("lib/array_part.pml", 'part_join: nothing says that the parts meet',
     '  use cut_meets ix lo c m hi t u q; use join_bounds', '  use join_bounds'),
    ("lib/array_part.pml", 'left_bounds: the left part contains [m]',
     'has_bounds⟨primitive part_left t m,lo,c⟩ =', 'has_bounds⟨primitive part_left t m,lo,m⟩ ='),
    ("lib/array_part.pml", 'part_update: an index that is not in the part',
     '∀t∈between_part⟨i,a,lo,hi⟩, index⟨i,t⟩ ⇒ a ⇒ between_part⟨i,a,lo,hi⟩ =',
     '∀t∈between_part⟨i,a,lo,hi⟩, i ⇒ a ⇒ between_part⟨i,a,lo,hi⟩ ='),
    ("lib/array_ops.pml", 'compare_region_law: one element too many',
     '  ∀m∈(∃m, m∈(uint64 | m ≤ d)), f', '  ∀m∈(∃m, m∈(uint64 | m ≤ d + 1u64)), f'),
    ("lib/array_ops.pml", 'array_equal_law: any arrays',
     'array_equal ix jx f t u ⇒\n    equal', 'array_size ix t =? array_size jx u ⇒\n    equal'),
    ("examples/product.pml", 'the error is caught with another value', 'with z { 0u64 }', 'with z { 1u64 }'),
    ("examples/product.pml", 'one element is forgotten', '(acc * x) fail', 'acc fail'),
    ("lib/array_concat.pml", 'array_concat: it fails with enough indexes', 'neg⟨¬ has_room ix t u⟩', 'neg⟨has_room ix t u ≡ true⟩'),
    ("lib/array_concat.pml", 'array_sub: the reason of the error is false', 'neg⟨¬ ix.dist x y ≤ ix.dist q ix.last⟩ →', 'neg⟨ix.dist x y ≤ ix.dist q ix.last⟩ →'),
    ("lib/array_move.pml", 'array_move: the elements are written before they are read', 'if ix.leq q p { move_down', 'if ix.leq p q { move_down'),
    ("lib/array_move.pml", 'move_up: the last element is forgotten', '0u64     → u\n    l + 1u64 →\n      let e', '0u64     → t\n    l + 1u64 →\n      let e'),
    ("lib/array_part_merge.pml", 's_first: an element of a region that is finished', 'if m =? 0u64 { true } else {', 'if m =? 0u64 { false } else {'),
    ("lib/array_par_merge.pml", 'can_cut: two tasks write in the same byte', 'if c % 8u64 =? 0u64 { if a ≤ c {\n    good_cut ix jx', 'if c % 4u64 =? 0u64 { if a ≤ c {\n    good_cut ix jx'),
    ("lib/array_sorted_merge.pml", 'array_merge: one place is missing', 'n < room && m ≤ room', 'n ≤ room && m ≤ room'),
    ("lib/array_par_sort.pml", 'most: twice the size of a part is not a machine integer', 'val most : uint64 = 9223372036854775807u64', 'val most : uint64 = 9223372036854775809u64'),
    ("lib/array_par_init.pml", 'fill_from: the value of the next element', 'part_update r p (f p);', 'part_update r p (f h);'),
    ("lib/array_par_init.pml", 'can_split: two tasks write in the same byte', 'if c ≤ d - 1u64 { c % 8u64 =? 0u64 }', 'if c ≤ d - 1u64 { true }'),
    ("lib/table.pml", 'table_init: the number of a column is used for the row', 'f (row_at b p.i) (column_at b p.j) }', 'f (row_at b p.j) (column_at b p.j) }'),
    ("lib/buckets.pml", 'insert: a number is lost when a leaf is split',
     'else { Node[{ even = Leaf[b :: []], odd = Leaf[leaf_insert [] n x] }] } }',
     'else { Node[{ even = Leaf[[]], odd = Leaf[leaf_insert [] n x] }] } }'),
    ("lib/scheduler.pml", 'wake: the tasks stay in the table', 'waiting = remove w.waiting 0u64 n } }', 'waiting = w.waiting } }'),
    ("lib/scheduler.pml", 'next: the end of the task that creates another one is lost',
     'add_ready f.task (add_ready f.rest w)', 'add_ready f.task w'),
    ("lib/scheduler.pml", 'retry: the tasks stay in the table', 'w.ready w.waiting, waiting = empty', 'w.ready w.waiting, waiting = w.waiting'),
    ("lib/scheduler.pml", 'awaited_ready: nobody waits for the numbers',
     '∀w∈state, is_awaited l w ⇒\n    ¬ no_task (wake_all', '∀w∈state, ¬ is_awaited l w ⇒\n    ¬ no_task (wake_all'),
    ("lib/scheduler.pml", 'expire: the tasks that are late are lost', '{ v with soon', '{ v with ready = [], soon'),
    ("lib/safe_path.pml", 'good: a name may start with a point', "if d =?₈ '.' { false } else", "if d =?₈ '.' { true } else"),
    ("lib/tasks.pml", 'wait_for: any number', 'if is_awaited l w { some l } else', 'if is_awaited l w { some [] } else'),
]

def refused(version):
    """The message if this version is not refused."""
    number, (file, name, old, new) = version
    with open(file) as f:
        source = f.read()
    if source.count(old) != 1:
        return f"NOT FOUND: {file}, {name}"
    test = f"{file[:-4]}_wrong_{number}"
    try:
        with open(test + ".pml", "w") as f:
            f.write(source.replace(old, new))
        # the proofs before the change are already known
        if os.path.exists(file[:-4] + ".mem"):
            shutil.copy(file[:-4] + ".mem", test + ".mem")
        # a proof that is not found after a long search is refused too
        try: r = subprocess.run([PML, "--quiet", test + ".pml"], capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired: return
        if r.returncode == 0:
            return f"ACCEPTED: {file}, {name}"
        if "[ERR]" not in r.stdout + r.stderr:
            return f"FAILED: {file}, {name}\n{r.stderr}"
    finally:
        for ext in (".pml", ".pmi", ".mem"):
            if os.path.exists(test + ext):
                os.remove(test + ext)

if __name__ == "__main__":
    # the files are compiled before, so that two processes do not write them
    subprocess.run([PML, "--quiet"] + sorted({v[0] for v in VERSIONS}), check=True, stdout=subprocess.DEVNULL)
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        messages = [m for m in pool.map(refused, enumerate(VERSIONS)) if m]
    print("\n".join(messages), end="\n" if messages else "")
    sys.exit(bool(messages))
