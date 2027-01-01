// Matrices for all the types of indexes: the rows and the columns have their own types and their first and last indexes.
// A table is a matrix of lib/matrix.pml, so all that is done on the matrices can be done on the tables.
include lib.bool
include lib.nat
include lib.nat_proofs
include lib.uint64
include lib.uint64_proofs
include lib.uint64_order
include lib.uint64_rec
include lib.array
include lib.index
include lib.array_part
include lib.vector
include lib.matrix
include lib.matrix_laws

// The bounds of a table: from [top] to [bottom], and from [left] to [right].
type frame⟨i,j⟩ = ∃b:ι, b∈
  { rows : indexes⟨i⟩ ; top : i ; bottom : i ; high : b.rows.leq b.top b.bottom
  ; cols : indexes⟨j⟩ ; left : j ; right : j ; wide : b.cols.leq b.left b.right
  ; shape : shape⟨b.rows.dist b.top b.bottom,b.cols.dist b.left b.right⟩ }
def height⟨b:τ⟩ = b.rows.dist b.top b.bottom
def width⟨b:τ⟩ = b.cols.dist b.left b.right
type row⟨b:τ,i⟩ = range⟨b.rows,i,b.top,b.bottom⟩
type column⟨b:τ,j⟩ = range⟨b.cols,j,b.left,b.right⟩
type table⟨b:τ,a⟩ = matrix⟨a,height⟨b⟩,width⟨b⟩⟩

// The number of a row, from 0, and the row with this number.
val row_number : ∀i j, ∀b∈frame⟨i,j⟩, ∀x∈row⟨b,i⟩, upto⟨height⟨b⟩⟩ = fun b x { use dist_leq b.rows b.top b.bottom x {} {}; b.rows.dist b.top x }
val column_number : ∀i j, ∀b∈frame⟨i,j⟩, ∀y∈column⟨b,j⟩, upto⟨width⟨b⟩⟩ = fun b y { use dist_leq b.cols b.left b.right y {} {}; b.cols.dist b.left y }
val table_get : ∀i j a, ∀b∈frame⟨i,j⟩, table⟨b,a⟩ ⇒ row⟨b,i⟩ ⇒ column⟨b,j⟩ ⇒ a = fun b t x y {
  matrix_get (b.rows.dist b.top b.bottom) (b.cols.dist b.left b.right) t (row_number b x) (column_number b y) }

// A cell has only one row and one column.
val same_cell : ∀n m∈uint64, shape⟨n,m⟩ ⇒ ∀i k∈upto⟨n⟩, ∀j l∈upto⟨m⟩, cell_index m i j ≡ cell_index m k l ⇒
    {} | i ≡ k | j ≡ l = fun n m h i k j l e {
  let different : (∀i k∈upto⟨n⟩, ∀j l∈upto⟨m⟩, cell_index m i j ≡ cell_index m k l ⇒ i < k ⇒ ∀x, x) = fun i k j l e c {
    use rows_apart n m i k j {} {} {} {}; use leq_refl64 k; use cell_leq n m k k l {} {} {} {};
    lt_absurd64 (cell_index m i j) (row_start m k) {} {} };
  if i < k { different i k j l {} {} } else { if k < i { different k i l j {} {} } else {
    use not_lt_leq i k {}; use not_lt_leq k i {}; use leq_anti64 i k {} {};
    let p = row_start m i; use add_comm p j; use add_comm p l; use add_sub j p; use add_sub l p; qed } } }

// The row and the column with these numbers.
val row_at : ∀i j, ∀b∈frame⟨i,j⟩, upto⟨height⟨b⟩⟩ ⇒ row⟨b,i⟩ = fun b d {
  let s = index_shift b.rows b.top b.bottom d b.high {}; use s.below; use s.above; b.rows.shift b.top d }
val column_at : ∀i j, ∀b∈frame⟨i,j⟩, upto⟨width⟨b⟩⟩ ⇒ column⟨b,j⟩ = fun b d {
  let s = index_shift b.cols b.left b.right d b.wide {}; use s.below; use s.above; b.cols.shift b.left d }

// The value of the cell with the number [q], from 0, row by row.
val cell_value : ∀i j a, ∀b∈frame⟨i,j⟩, (row⟨b,i⟩ ⇒ column⟨b,j⟩ ⇒ a) ⇒ upto⟨cell_index width⟨b⟩ height⟨b⟩ width⟨b⟩⟩ ⇒ a = fun b f q {
  use b.shape; let p = find_position (b.rows.dist b.top b.bottom) (b.cols.dist b.left b.right) q {} {};
  f (row_at b p.i) (column_at b p.j) }
val table_init : ∀i j a, ∀b∈frame⟨i,j⟩, (row⟨b,i⟩ ⇒ column⟨b,j⟩ ⇒ a) ⇒ table⟨b,a⟩ = fun b f {
  let n = b.rows.dist b.top b.bottom; let m = b.cols.dist b.left b.right; use b.shape;
  vector_init (cell_index m n m) (cell_value b f) }

val table_init_law : ∀i j a, ∀b∈frame⟨i,j⟩, ∀f∈(row⟨b,i⟩ ⇒ column⟨b,j⟩ ⇒ a), ∀x∈row⟨b,i⟩, ∀y∈column⟨b,j⟩,
    table_get b (table_init b f) x y ≡ f x y = fun b f x y {
  let n = b.rows.dist b.top b.bottom; let m = b.cols.dist b.left b.right; use b.shape;
  let c = row_number b x; let d = column_number b y; let q = cell_index m c d; let t = table_init b f;
  use leq_refl64 n; use cell_leq n m c n d {} {} {} {}; use get_law n m t c d;
  use vector_init_law (cell_index m n m) (cell_value b f) q;
  let p = find_position n m q {} {}; use p.eq; use same_cell n m {} c p.i d p.j {};
  use shift_dist b.rows b.top x {}; use shift_dist b.cols b.left y {}; qed }

// Two tables with the same elements are equal.
val table_ext : ∀i j a, ∀b∈frame⟨i,j⟩, ∀t u∈table⟨b,a⟩,
    (∀x∈row⟨b,i⟩, ∀y∈column⟨b,j⟩, table_get b t x y ≡ table_get b u x y) ⇒ t ≡ u = fun b t u h {
  let n = b.rows.dist b.top b.bottom; let m = b.cols.dist b.left b.right;
  let same : (∀c∈upto⟨n⟩, ∀d∈upto⟨m⟩, array_get t (cell_index m c d) ≡ array_get u (cell_index m c d)) = fun c d {
    let x = row_at b c; let y = column_at b d; use h x y;
    let r = index_shift b.rows b.top b.bottom c b.high {}; use r.dist; let s = index_shift b.cols b.left b.right d b.wide {}; use s.dist;
    use get_law n m t c d; use get_law n m u c d; qed };
  matrix_ext n m t u same }
