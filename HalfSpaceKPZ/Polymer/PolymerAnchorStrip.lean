module

public import HalfSpaceKPZ.Polymer.PolymerAnchorExterior
public import HalfSpaceKPZ.Polymer.GeometricRSKGreene
public import HalfSpaceKPZ.Polymer.StripPathDeterminant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Strip transfer matrices in vertical crossing rectangles -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem stripRowTransfer_upper {n : ℕ} (w : Fin n → ℝ) :
    (stripRowTransfer w).IsUpperTriangular := by
  intro a b h
  change b < a at h
  rw [stripRowTransfer, ite_eq_right (not_le_of_gt h)]

private theorem stripTransfer_upper {n : ℕ} (rows : List (Fin n → ℝ)) :
    (stripTransfer rows).IsUpperTriangular := by
  induction rows with
  | nil => exact Matrix.blockTriangular_one
  | cons w ws ih =>
    rw [stripTransfer, List.map_cons, List.prod_cons]
    exact (stripRowTransfer_upper w).mul ih

private theorem map_Icc_column_embedding {m n : ℕ} (e : Fin m ↪o Fin n)
    (hinterval : ∀ (a b : Fin m) (c : Fin n), e a ≤ c → c ≤ e b → c ∈ Set.range e)
    (a b : Fin m) : (Finset.Icc a b).map e.toEmbedding = Finset.Icc (e a) (e b) := by
  ext c
  simp only [Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨d, ⟨had, hdb⟩, rfl⟩
    exact ⟨e.monotone had, e.monotone hdb⟩
  · rintro ⟨hac, hcb⟩
    obtain ⟨d, rfl⟩ := hinterval a b c hac hcb
    exact ⟨d, ⟨e.le_iff_le.mp hac, e.le_iff_le.mp hcb⟩, rfl⟩

private theorem stripRowTransfer_submatrix {m n : ℕ} (e : Fin m ↪o Fin n)
    (hinterval : ∀ (a b : Fin m) (c : Fin n), e a ≤ c → c ≤ e b → c ∈ Set.range e)
    (w : Fin n → ℝ) :
    (stripRowTransfer w).submatrix e e = stripRowTransfer (w ∘ e) := by
  ext a b
  change stripRowTransfer w (e a) (e b) = stripRowTransfer (w ∘ e) a b
  by_cases hab : a ≤ b
  · rw [stripRowTransfer, stripRowTransfer, ite_eq_left (e.monotone hab), ite_eq_left hab,
      ← map_Icc_column_embedding e hinterval, Finset.prod_map]
    rfl
  · rw [stripRowTransfer, stripRowTransfer, ite_eq_right (fun h ↦ hab (e.le_iff_le.mp h)),
      ite_eq_right hab]

private theorem submatrix_mul_of_upper {m n : ℕ} (e : Fin m ↪o Fin n)
    (hinterval : ∀ (a b : Fin m) (c : Fin n), e a ≤ c → c ≤ e b → c ∈ Set.range e)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  let f (c : Fin n) := A (e a) c * B c (e b)
  change (∑ c : Fin n, f c) = ∑ c : Fin m, f (e c)
  calc
    _ = ∑ c ∈ Finset.univ.map e.toEmbedding, f c := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
      dsimp only [f]
      by_cases hac : e a ≤ c
      · by_cases hcb : c ≤ e b
        · obtain ⟨d, rfl⟩ := hinterval a b c hac hcb
          exact (hc (Finset.mem_map.mpr ⟨d, Finset.mem_univ _, rfl⟩)).elim
        · rw [hB (lt_of_not_ge hcb), mul_zero]
      · rw [hA (lt_of_not_ge hac), zero_mul]
    _ = _ := Finset.sum_map _ _ _

/-- Restricting entry and exit to an interval of columns is equivalent to
restricting the row weights to that interval. -/
theorem stripTransfer_submatrix {m n : ℕ} (e : Fin m ↪o Fin n)
    (hinterval : ∀ (a b : Fin m) (c : Fin n), e a ≤ c → c ≤ e b → c ∈ Set.range e)
    (rows : List (Fin n → ℝ)) :
    (stripTransfer rows).submatrix e e = stripTransfer (rows.map (· ∘ e)) := by
  induction rows with
  | nil =>
    ext a b
    simp only [stripTransfer, List.map_nil, List.prod_nil, Matrix.submatrix_apply, Matrix.one_apply,
      e.injective.eq_iff]
  | cons w ws ih =>
    simp only [stripTransfer, List.map_cons, List.prod_cons] at ih ⊢
    change (stripRowTransfer w * stripTransfer ws).submatrix e e =
      stripRowTransfer (w ∘ e) * stripTransfer (ws.map (· ∘ e))
    rw [submatrix_mul_of_upper e hinterval (stripRowTransfer_upper w) (stripTransfer_upper ws),
      stripRowTransfer_submatrix e hinterval]
    exact congrArg _ ih

/-- The interval of length `width` beginning at column `offset`. -/
@[expose] def stripColumnInterval {n width : ℕ} (offset : ℕ) (h : offset + width ≤ n) :
    Fin width ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨offset + i.val, by omega⟩) (by
    intro i j hij
    change offset + i.val < offset + j.val
    exact Nat.add_lt_add_left hij _)

theorem stripColumnInterval_range_convex {n width offset : ℕ} (h : offset + width ≤ n)
    (a b : Fin width) (c : Fin n) (hac : stripColumnInterval offset h a ≤ c)
    (hcb : c ≤ stripColumnInterval offset h b) :
    c ∈ Set.range (stripColumnInterval offset h) := by
  change offset + a.val ≤ c.val at hac
  change c.val ≤ offset + b.val at hcb
  have hb := b.isLt
  refine ⟨⟨c.val - offset, by omega⟩, Fin.ext ?_⟩
  change offset + (c.val - offset) = c.val
  omega

/-- Read the rectangle left to right within each row and bottom to top across
rows. The first lattice coordinate is horizontal. -/
@[expose] def verticalStripRows (w : Site → ℝ) (left bottom : ℤ) (height width : ℕ) :
    List (Fin width → ℝ) :=
  List.ofFn (fun r : Fin height ↦ fun c : Fin width ↦ w (left + c.val, bottom + r.val))

/-- Index a square input with the row direction pointing up the lattice. -/
@[expose] def verticalAnchorEmbedding (P : ℤ) (n : ℕ) : (Fin n × Fin n) ↪ Site :=
  (Equiv.prodComm (Fin n) (Fin n)).toEmbedding.trans (anchorSquareEmbedding P n)

theorem verticalAnchorEmbedding_mem {P : ℤ} {n : ℕ} (p : Fin (n + 1) × Fin (n + 1)) :
    verticalAnchorEmbedding P (n + 1) p ∈ Set.Icc P (P + n) ×ˢ Set.Icc P (P + n) :=
  anchorSquareEmbedding_mem p.swap

/-- Transposing the lattice indexing leaves the independent symmetric
anchor input values unchanged. -/
theorem symmetricWeights_verticalAnchorEmbedding_lower {P : ℤ} {n : ℕ}
    (bulk : Site → ℝ) (boundary : ℤ → ℝ) (p : GRSKLowerIndex n) :
    symmetricWeights bulk boundary (verticalAnchorEmbedding P n p.val) =
      symmetricWeights bulk boundary (anchorLowerEmbedding P n p) :=
  symmetricWeights_swap bulk boundary (anchorLowerEmbedding P n p)

/-- On an actual lattice square, the gRSK row transfer uses the vertical
direction of the crossing rectangles. -/
theorem grskRows_eq_verticalStripRows {P : ℤ} {n : ℕ} {w : Site → ℝ}
    (W : GRSKRectangle n n) (hW : ∀ p, (W p).val = w (verticalAnchorEmbedding P n p)) :
    grskRows W le_rfl = verticalStripRows w P P n n := by
  unfold grskRows verticalStripRows
  congr 1
  funext r c
  rw [hW]
  rfl

private theorem verticalStripRows_append (w : Site → ℝ) (left bottom : ℤ) (h₁ h₂ width : ℕ) :
    verticalStripRows w left bottom (h₁ + h₂) width =
      verticalStripRows w left bottom h₁ width ++ verticalStripRows w left (bottom + h₁) h₂ width := by
  unfold verticalStripRows
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext r c
  simp [Fin.val_natAdd, Nat.cast_add, add_assoc]

/-- Restrict the transfer matrix of a vertical strip to a horizontal interval
inside the strip. -/
theorem verticalStripTransfer_submatrix (w : Site → ℝ) (left bottom : ℤ)
    (height n width offset : ℕ) (h : offset + width ≤ n) :
    (stripTransfer (verticalStripRows w left bottom height n)).submatrix
      (stripColumnInterval offset h) (stripColumnInterval offset h) =
        stripTransfer (verticalStripRows w (left + offset) bottom height width) := by
  rw [stripTransfer_submatrix _ (stripColumnInterval_range_convex h)]
  congr 1
  unfold verticalStripRows
  rw [List.map_ofFn]
  congr 1
  funext r c
  change w (left + ((offset + c.val : ℕ) : ℤ), bottom + r.val) =
    w (left + offset + c.val, bottom + r.val)
  rw [Nat.cast_add, add_assoc]

/-- Glue the bottom exterior, the horizontally restricted anchor, and the top
exterior, in that order. The height of either exterior may be zero. -/
theorem verticalStripTransfer_glue (w : Site → ℝ) (left bottom : ℤ)
    (below anchor above n width offset : ℕ) (h : offset + width ≤ n) :
    stripTransfer (verticalStripRows w (left + offset) bottom (below + anchor + above) width) =
      stripTransfer (verticalStripRows w (left + offset) bottom below width) *
        (stripTransfer (verticalStripRows w left (bottom + below) anchor n)).submatrix
          (stripColumnInterval offset h) (stripColumnInterval offset h) *
        stripTransfer (verticalStripRows w (left + offset) (bottom + (below + anchor : ℕ)) above width) := by
  rw [verticalStripRows_append, stripTransfer_append, verticalStripRows_append, stripTransfer_append,
    verticalStripTransfer_submatrix]

/-- The crossing multipath data are minors of the glued exterior and anchor
transfers, with inclusive vertex weights on each row. -/
theorem det_verticalStripTransfer_glue_eq_disjoint_families (w : Site → ℝ) (left bottom : ℤ)
    (below anchor above n width offset : ℕ) (h : offset + width ≤ n)
    {k : ℕ} (a b : Fin k → Fin width) (ha : StrictMono a) (hb : StrictMono b) :
    let rows := verticalStripRows w (left + offset) bottom (below + anchor + above) width
    let middle := (stripTransfer (verticalStripRows w left (bottom + below) anchor n)).submatrix
      (stripColumnInterval offset h) (stripColumnInterval offset h)
    let lower := stripTransfer (verticalStripRows w (left + offset) bottom below width)
    let upper := stripTransfer
      (verticalStripRows w (left + offset) (bottom + (below + anchor : ℕ)) above width)
    ((lower * middle * upper).submatrix a b).det =
      ∑ P ∈ (Finset.univ : Finset (Fin k → StripPath width rows.length)).filter stripPathFamilyDisjoint,
        if ∀ i, P i 0 = a i ∧ P i (Fin.last rows.length) = b i then
          ∏ i, stripPathWeight rows (P i) else 0 := by
  dsimp only
  rw [← verticalStripTransfer_glue w left bottom below anchor above n width offset h]
  exact det_stripTransfer_eq_disjoint_path_families _ a b ha hb

private def previousSite (q : Site) (b : Bool) : Site :=
  if b then (q.1 - 1, q.2) else (q.1, q.2 - 1)

private theorem step_eq_iff_previousSite {p q : Site} (b : Bool) :
    step p b = q ↔ p = previousSite q b := by
  obtain ⟨x,y⟩ := p
  obtain ⟨X,Y⟩ := q
  cases b <;> simp [step, previousSite, Prod.mk.injEq] <;> omega

private theorem time_previousSite (q : Site) (b : Bool) :
    time (previousSite q b) = time q - 1 := by
  cases b <;> simp [previousSite, time] <;> omega

private theorem endpoint_append_single (p : Site) (u : List Bool) (b : Bool) :
    endpoint p (u ++ [b]) = step (endpoint p u) b := by
  simp [endpoint, List.foldl_append]

private theorem pathWeight_append_single (w : Site → ℝ) (p : Site) (u : List Bool) (b : Bool) :
    pathWeight w p (u ++ [b]) = pathWeight w p u * w (step (endpoint p u) b) := by
  induction u generalizing p with
  | nil => simp [pathWeight_cons, endpoint]
  | cons c u ih =>
    simp [pathWeight_cons, ih, endpoint, mul_assoc]

/-- The inclusive partition recurrence obtained by separating the final
lattice step. Each term acquires the terminal weight exactly once. -/
theorem partition_eq_last_step (w : Site → ℝ) {p q : Site} (ht : time p < time q) :
    partition w p q = w q * (partition w p (q.1, q.2 - 1) + partition w p (q.1 - 1, q.2)) := by
  let n := stepCount p q - 1
  have hn : stepCount p q = n + 1 := by
    dsimp [n]
    unfold stepCount
    omega
  have hpred (b : Bool) : stepCount p (previousSite q b) = n := by
    dsimp [n]
    unfold stepCount
    rw [time_previousSite]
    omega
  have hsum : partition w p q = ∑ b : Bool, partition w p (previousSite q b) * w q := by
    unfold partition
    rw [hn]
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hpred, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    simp only [e, Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
      List.concat_eq_append, endpoint_append_single, step_eq_iff_previousSite,
      pathWeight_append_single]
    by_cases h : endpoint p (List.ofFn f) = previousSite q b
    · simp only [h, ite_true]
      have hs := (step_eq_iff_previousSite (p := previousSite q b) (q := q) b).mpr rfl
      rw [hs]
    · simp [h]
  rw [hsum, Fintype.sum_bool]
  simp only [previousSite, Bool.false_eq_true, ite_false, ite_true]
  ring

private theorem verticalStripRows_succ (w : Site → ℝ) (left bottom : ℤ) (m n : ℕ) :
    verticalStripRows w left bottom (m + 1) n =
      verticalStripRows w left bottom m n ++ [fun c : Fin n ↦ w (left + c.val, bottom + m)] := by
  rw [verticalStripRows_append]
  congr 1
  simp [verticalStripRows, List.ofFn_succ]

/-- The one-path strip transfer agrees with the inclusive lattice partition
function for a southwest start and any exit on the last row. -/
theorem verticalStripTransfer_apply_eq_partition (w : Site → ℝ) (left bottom : ℤ)
    (m n : ℕ) (j : Fin (n + 1)) :
    stripTransfer (verticalStripRows w left bottom (m + 1) (n + 1)) 0 j =
      partition w (left, bottom) (left + j.val, bottom + m) := by
  let T (r : ℕ) (c : Fin (n + 1)) :=
    stripTransfer (verticalStripRows w left bottom r (n + 1)) 0 c
  let Z (r c : ℤ) := partition w (left, bottom) (left + c, bottom + r)
  have ht0 (c : Fin (n + 1)) : T 0 c = if c = 0 then 1 else 0 := by
    simp [T, verticalStripRows, stripTransfer, Matrix.one_apply, eq_comm]
  have htcol (r : ℕ) : T (r + 1) 0 = w (left, bottom + r) * T r 0 := by
    dsimp only [T]
    rw [verticalStripRows_succ, stripTransfer_append_column_zero]
    simp
  have htrow (r : ℕ) (c : Fin n) :
      T (r + 1) c.succ = w (left + c.val + 1, bottom + r) *
        (T r c.succ + T (r + 1) c.castSucc) := by
    dsimp only [T]
    rw [verticalStripRows_succ, stripTransfer_append_column_succ]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc]
  have hz (r c : ℤ) (h : 0 < r + c) :
      Z r c = w (left + c, bottom + r) * (Z (r - 1) c + Z r (c - 1)) := by
    unfold Z
    rw [partition_eq_last_step w (by simp [time]; omega)]
    simp only [add_sub_assoc]
  have hzcol (r : ℕ) :
      Z (r + 1) 0 = w (left, bottom + r + 1) * Z r 0 := by
    have hzero : Z ((r : ℤ) + 1) (-1) = 0 :=
      partition_eq_zero_of_not_le w (by simp)
    rw [hz _ _ (by omega)]
    simp [hzero, add_assoc]
  have hzrow (c : ℕ) :
      Z 0 (c + 1) = w (left + c + 1, bottom) * Z 0 c := by
    have hzero : Z (-1) ((c : ℤ) + 1) = 0 :=
      partition_eq_zero_of_not_le w (by simp)
    rw [hz _ _ (by omega)]
    simp [hzero, add_assoc]
  have hzsucc (r c : ℕ) :
      Z (r + 1) (c + 1) = w (left + c + 1, bottom + r + 1) *
        (Z r (c + 1) + Z (r + 1) c) := by
    rw [hz _ _ (by omega)]
    simp [add_assoc]
  change T (m + 1) j = Z m j.val
  induction m generalizing j with
  | zero =>
    induction j using Fin.induction with
    | zero => simp [htcol, ht0, Z]
    | succ c ih =>
      rw [htrow, ht0, ite_eq_right (Fin.succ_ne_zero _), zero_add, ih]
      simp [hzrow, Fin.val_succ]
  | succ r ihr =>
    induction j using Fin.induction with
    | zero =>
      rw [htcol, ihr]
      simp [hzcol, Nat.cast_succ, add_assoc]
    | succ c ihc =>
      rw [htrow, ihr, ihc]
      simp [hzsucc, Fin.val_succ, Nat.cast_succ, add_assoc]

/-- The transfer between the corner columns of a nonempty rectangle gives
its southwest-to-northeast lattice partition. -/
theorem verticalStripTransfer_corner_eq_partition (w : Site → ℝ) (left bottom : ℤ) (m n : ℕ) :
    stripTransfer (verticalStripRows w left bottom (m + 1) (n + 1)) 0 (Fin.last n) =
      partition w (left, bottom) (left + n, bottom + m) :=
  verticalStripTransfer_apply_eq_partition w left bottom m n (Fin.last n)

/-- The actual one-path partition in `U_k` is the corner of the glued
transfer, with base square side indices from `P` through `P+n`. -/
theorem partition_U_eq_gluedTransfer (w : Site → ℝ) (P : ℤ) (n k : ℕ) (hk : 2 * k ≤ n) :
    let I := stripColumnInterval (n := n + 1) (width := n - 2 * k + 1) k (by omega)
    let A := (stripTransfer (verticalStripRows w P P (n + 1) (n + 1))).submatrix I I
    let L := stripTransfer (verticalStripRows w (P + k) (P - k) k (n - 2 * k + 1))
    let U := stripTransfer (verticalStripRows w (P + k) (P + n + 1) k (n - 2 * k + 1))
    partition w (P + k, P - k) (P + n - k, P + n + k) =
      (L * A * U) 0 (Fin.last (n - 2 * k)) := by
  dsimp only
  have h := verticalStripTransfer_glue w P (P - k) k (n + 1) k (n + 1) (n - 2 * k + 1) k
    (by omega)
  have hg := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 (Fin.last (n - 2 * k))) h
  have hheight : k + (n + 1) + k = n + 2 * k + 1 := by omega
  have hmid : P - (k : ℤ) + k = P := by omega
  have habove : P - (k : ℤ) + (↑(k + (n + 1)) : ℤ) = P + n + 1 := by omega
  have hright : P + (k : ℤ) + (↑(n - 2 * k) : ℤ) = P + n - k := by omega
  have htop : P - (k : ℤ) + (↑(n + 2 * k) : ℤ) = P + n + k := by omega
  rw [hheight, verticalStripTransfer_corner_eq_partition, hright, htop, hmid, habove] at hg
  exact hg

/-- The actual one-path partition in `V_k` is the corner of the glued
transfer with only a top exterior. -/
theorem partition_V_eq_gluedTransfer (w : Site → ℝ) (P : ℤ) (n k : ℕ) (hk : 2 * k ≤ n) :
    let I := stripColumnInterval (n := n + 1) (width := n - 2 * k + 1) 0 (by omega)
    let A := (stripTransfer (verticalStripRows w P P (n + 1) (n + 1))).submatrix I I
    let U := stripTransfer (verticalStripRows w P (P + n + 1) (2 * k) (n - 2 * k + 1))
    partition w (P, P) (P + n - 2 * k, P + n + 2 * k) =
      (A * U) 0 (Fin.last (n - 2 * k)) := by
  dsimp only
  have h := verticalStripTransfer_glue w P P 0 (n + 1) (2 * k) (n + 1) (n - 2 * k + 1) 0
    (by omega)
  have hg := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 (Fin.last (n - 2 * k))) h
  have hheight : 0 + (n + 1) + 2 * k = n + 2 * k + 1 := by omega
  have hright : P + (↑(n - 2 * k) : ℤ) = P + n - 2 * k := by omega
  have htop : P + (↑(n + 2 * k) : ℤ) = P + n + 2 * k := by omega
  rw [hheight, verticalStripTransfer_corner_eq_partition] at hg
  simp only [Nat.cast_zero, add_zero] at hg
  rw [hright, htop] at hg
  simpa [verticalStripRows, stripTransfer, Nat.cast_add, add_assoc] using hg

private theorem measurable_matrixMul_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ a b, Measurable fun ω ↦ A ω a b) (hB : ∀ a b, Measurable fun ω ↦ B ω a b)
    (a b : Fin n) : Measurable fun ω ↦ (A ω * B ω) a b := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun c _ ↦ (hA _ _).mul (hB _ _)

/-- Every transfer coefficient is measurable in the site weights of a
vertical strip. -/
theorem measurable_verticalStripTransfer_apply {Ω : Type*} [MeasurableSpace Ω]
    (w : Ω → Site → ℝ) (hw : ∀ p, Measurable fun ω ↦ w ω p)
    (left bottom : ℤ) (height width : ℕ) (a b : Fin width) :
    Measurable fun ω ↦ stripTransfer (verticalStripRows (w ω) left bottom height width) a b := by
  induction height generalizing a b with
  | zero => simpa only [verticalStripRows, List.ofFn_zero, stripTransfer, List.map_nil, List.prod_nil]
      using (measurable_const : Measurable fun _ : Ω ↦ (1 : Matrix (Fin width) (Fin width) ℝ) a b)
  | succ height ih =>
    simp_rw [verticalStripRows_succ, stripTransfer_append]
    apply measurable_matrixMul_apply ih _ a b
    intro i j
    have hsingle (ω : Ω) :
        stripTransfer [fun c : Fin width ↦ w ω (left + c.val, bottom + height)] =
          stripRowTransfer (fun c : Fin width ↦ w ω (left + c.val, bottom + height)) := by
      simp [stripTransfer]
    simp_rw [hsingle]
    by_cases h : i ≤ j
    · simp only [stripRowTransfer, ite_eq_left h]
      exact Finset.measurable_prod _ fun c _ ↦ hw _
    · simp only [stripRowTransfer, ite_eq_right h]
      exact measurable_const

/-- The multipath minor of the glued transfer is measurable in the
reconstructed anchor coefficients and in the exterior site weights. -/
theorem measurable_gluedVerticalStrip_minor {Ω : Type*} [MeasurableSpace Ω]
    (w : Ω → Site → ℝ) (hw : ∀ p, Measurable fun ω ↦ w ω p)
    (left bottom : ℤ) (below anchor above n width offset : ℕ) (h : offset + width ≤ n)
    (A : Ω → Fin n → Fin n → ℝ) (hA : ∀ i j, Measurable fun ω ↦ A ω i j)
    {k : ℕ} (a b : Fin k → Fin width) :
    Measurable fun ω ↦
      let I := stripColumnInterval offset h
      let L := stripTransfer (verticalStripRows (w ω) (left + offset) bottom below width)
      let U := stripTransfer (verticalStripRows (w ω) (left + offset)
        (bottom + (below + anchor : ℕ)) above width)
      ((L * (Matrix.of (A ω)).submatrix I I * U).submatrix a b).det := by
  let I := stripColumnInterval offset h
  let L (ω : Ω) := stripTransfer (verticalStripRows (w ω) (left + offset) bottom below width)
  let U (ω : Ω) := stripTransfer (verticalStripRows (w ω) (left + offset)
    (bottom + (below + anchor : ℕ)) above width)
  let B (ω : Ω) := (Matrix.of (A ω)).submatrix I I
  have hL (i j : Fin width) : Measurable fun ω ↦ L ω i j :=
    measurable_verticalStripTransfer_apply w hw _ _ _ _ i j
  have hU (i j : Fin width) : Measurable fun ω ↦ U ω i j :=
    measurable_verticalStripTransfer_apply w hw _ _ _ _ i j
  have hB (i j : Fin width) : Measurable fun ω ↦ B ω i j := hA (I i) (I j)
  change Measurable fun ω ↦ ((L ω * B ω * U ω).submatrix a b).det
  simp only [Matrix.det_apply, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
  refine Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul ?_
  exact Finset.measurable_prod _ fun j _ ↦
    measurable_matrixMul_apply (measurable_matrixMul_apply hL hB) hU (a (σ j)) (b j)

/-- A lower exterior strip uses only sites below the anchor square. -/
theorem verticalStripRows_belowAnchor_eq_of_eqOn {w v : Site → ℝ} {P : ℤ}
    {n offset width below : ℕ} (hwidth : offset + width ≤ n + 1)
    (hE : Set.EqOn w v (anchorExteriorSites P (P + n))) :
    verticalStripRows w (P + offset) (P - below) below width =
      verticalStripRows v (P + offset) (P - below) below width := by
  unfold verticalStripRows
  apply congrArg List.ofFn
  funext r c
  apply hE
  have hr := r.isLt
  have hc := c.isLt
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rintro ⟨h, _⟩
  change P ≤ P - (below : ℤ) + r.val at h
  omega

/-- An upper exterior strip uses only sites above the anchor square. -/
theorem verticalStripRows_aboveAnchor_eq_of_eqOn {w v : Site → ℝ} {P : ℤ}
    {n offset width above : ℕ} (hwidth : offset + width ≤ n + 1)
    (hE : Set.EqOn w v (anchorExteriorSites P (P + n))) :
    verticalStripRows w (P + offset) (P + n + 1) above width =
      verticalStripRows v (P + offset) (P + n + 1) above width := by
  unfold verticalStripRows
  apply congrArg List.ofFn
  funext r c
  apply hE
  have hc := c.isLt
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rintro ⟨_, h⟩
  change P + (n : ℤ) + 1 + r.val ≤ P + n at h
  omega

/-- The partition in `U_k` depends on the anchor only through its transfer
matrix and on weights in the vertical exterior. -/
theorem partition_U_eq_of_anchorTransfer_eq {w v : Site → ℝ} {P : ℤ} {n k : ℕ} (hk : 2 * k ≤ n)
    (hA : stripTransfer (verticalStripRows w P P (n + 1) (n + 1)) =
      stripTransfer (verticalStripRows v P P (n + 1) (n + 1)))
    (hE : Set.EqOn w v (anchorExteriorSites P (P + n))) :
    partition w (P + k, P - k) (P + n - k, P + n + k) =
      partition v (P + k, P - k) (P + n - k, P + n + k) := by
  rw [partition_U_eq_gluedTransfer w P n k hk, partition_U_eq_gluedTransfer v P n k hk]
  rw [hA, verticalStripRows_belowAnchor_eq_of_eqOn (by omega) hE,
    verticalStripRows_aboveAnchor_eq_of_eqOn (by omega) hE]

/-- The partition in `V_k` depends on the anchor only through its transfer
matrix and on weights in the vertical exterior. -/
theorem partition_V_eq_of_anchorTransfer_eq {w v : Site → ℝ} {P : ℤ} {n k : ℕ} (hk : 2 * k ≤ n)
    (hA : stripTransfer (verticalStripRows w P P (n + 1) (n + 1)) =
      stripTransfer (verticalStripRows v P P (n + 1) (n + 1)))
    (hE : Set.EqOn w v (anchorExteriorSites P (P + n))) :
    partition w (P, P) (P + n - 2 * k, P + n + 2 * k) =
      partition v (P, P) (P + n - 2 * k, P + n + 2 * k) := by
  rw [partition_V_eq_gluedTransfer w P n k hk, partition_V_eq_gluedTransfer v P n k hk]
  have hU := verticalStripRows_aboveAnchor_eq_of_eqOn
    (offset := 0) (above := 2 * k) (width := n - 2 * k + 1) (by omega) hE
  rw [hA]
  simp only [Nat.cast_zero, add_zero] at hU
  rw [hU]

end HalfSpaceKPZ.Polymer
