import SixVertexJams.ScalarWallTail
import SixVertexJams.ResamplingWeights

namespace SixVertexJams

open Set

noncomputable section

namespace RowBridge

/-- A downward deviation at one specified row of a scalar bridge. -/
def belowAt {n : ℕ} (t : Fin (n + 1)) (level : ℝ) : Set (Fin (n + 1) → ℤ) :=
  {x | (x t : ℝ) < level}

private def roundedFreeData {n B : ℕ} (a b : Fin B) : Data 0 n B :=
  ⟨fun _ => a, fun _ => b, Wall.absent n, Wall.absent n⟩

private theorem roundedFreeData_ordered {n B : ℕ} (a b : Fin B) (D : Data 0 n B)
    (hUpper : D.upper = Wall.absent n) (ha : a ≤ D.start 0) (hb : b ≤ D.finish 0) :
    (roundedFreeData a b).Ordered D := by
  constructor
  · intro j
    have hj : j = 0 := Fin.ext (by have hj := j.isLt; omega)
    simpa [hj, roundedFreeData] using ha
  · intro j
    have hj : j = 0 := Fin.ext (by have hj := j.isLt; omega)
    simpa [hj, roundedFreeData] using hb
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)
  · intro t y hy
    rw [hUpper] at hy
    cases (show (none : Option ℤ) = some y from hy)
  · intro t y hy
    cases (show (none : Option ℤ) = some y from hy)
  · intro t y hy
    rw [hUpper] at hy
    cases (show (none : Option ℤ) = some y from hy)

/-- Remove the lower wall and lower each endpoint to an integer between its
affine witness level and one column below. The lowered chord lies within one column of that line. -/
theorem exists_belowLine_tail_of_affine_endpoints
    (W : Weights) (hW : W.admissible) {α β : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∃ c > 0, ∀ {n B : ℕ} (origin : ℤ) (D : Data 0 n B)
      (_hPos : 0 < partition W origin D) (_hUpper : D.upper = Wall.absent n)
      (_hn : 0 < n) (_hLong : 1 / (n : ℝ) ≤ α / 2)
      (base v : ℝ) (_hv : v ∈ Icc α β)
      (_hStart : base ≤ (column origin (D.start 0) : ℝ))
      (_hFinish : base + v * n ≤ (column origin (D.finish 0) : ℝ))
      (u : ℝ) (_hu : 0 ≤ u),
      scalarEventProbability W origin D (lowerTailEvent v base (1 + u)) ≤
        C * Real.exp (-c * min (u ^ 2 / n) u) := by
  have hS : Icc (α / 2) (β + 1) ⊆ Ioi (0 : ℝ) :=
    fun _ hx => (half_pos hα).trans_le hx.1
  obtain ⟨C, hC, c, hc, hFree⟩ := exists_freeScalarDeviation_tail W isCompact_Icc hS
  refine ⟨C, hC, c, hc, ?_⟩
  intro n B origin D hPos hUpper hn hLong base v hv hStart hFinish u hu
  obtain ⟨shift, B', hWide, a, b, ha, hb⟩ :=
    expand_has_endpoints origin ⌈base - 1⌉ ⌈base - 1 + v * n⌉ B
  let o : ℤ := origin - shift
  let E := D.expand shift hWide
  let F : Data 0 n B' := roundedFreeData a b
  obtain ⟨hab, hq, hChord⟩ :=
    roundedComparison_bounds hn hα hv hLong o a b ha hb
  have hOld : 0 < partition W o E := by
    rw [show partition W o E = partition W origin D from partition_expand W origin D shift hWide]
    exact hPos
  have hUpper' : E.upper = Wall.absent n := hUpper
  obtain ⟨hES, hEF⟩ := column_expand_endpoint origin D shift hWide
  have hA : a ≤ E.start 0 := by
    apply (column_le_iff o _ _).mp
    change column o a ≤ column (origin - (shift : ℤ)) ((D.expand shift hWide).start 0)
    rw [ha, hES]
    have hFloor := Int.ceil_lt_add_one (base - 1)
    exact_mod_cast (show (↑(⌈base - 1⌉ : ℤ) : ℝ) ≤ (column origin (D.start 0) : ℝ) by linarith)
  have hB : b ≤ E.finish 0 := by
    apply (column_le_iff o _ _).mp
    change column o b ≤ column (origin - (shift : ℤ)) ((D.expand shift hWide).finish 0)
    rw [hb, hEF]
    have hFloor := Int.ceil_lt_add_one (base - 1 + v * n)
    exact_mod_cast (show (↑(⌈base - 1 + v * n⌉ : ℤ) : ℝ) ≤
      (column origin (D.finish 0) : ℝ) by linarith)
  have hF : 0 < partition W o F :=
    partition_withoutWalls_pos W o F hn (show F.start 0 ≤ F.finish 0 from hab)
  let A : Set (Fin (n + 1) → ℤ) := lowerTailEvent v base (1 + u)
  let q := ((b.val - a.val : ℕ) : ℝ) / n
  have hDom : A ⊆ absoluteChordEvent (column o a) q u := by
    rintro x ⟨t, hx⟩
    refine ⟨t, ?_⟩
    have hLine := (hChord t.val (Nat.le_of_lt_succ t.isLt)).1
    have h := show (x t : ℝ) - (column o a : ℝ) - q * t.val < -u by linarith
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  have hDecreasing : ∀ ⦃x y⦄, x ≤ y → y ∈ A → x ∈ A := by
    rintro x y hxy ⟨t, ht⟩
    have h : (x t : ℝ) ≤ (y t : ℝ) := by exact_mod_cast hxy t
    exact ⟨t, (sub_le_sub_right h _).trans_lt ht⟩
  change scalarEventProbability W origin D A ≤ _
  calc
    _ = scalarEventProbability W o E A := (scalarEventProbability_expand W origin D shift hWide A).symm
    _ ≤ scalarEventProbability W o F A :=
      scalarEventProbability_decreasing_data W hW o
        (roundedFreeData_ordered a b E hUpper' hA hB) hF hOld A hDecreasing
    _ ≤ scalarEventProbability W o F (absoluteChordEvent (column o a) q u) :=
      scalarEventProbability_mono_set W o F hDom
    _ ≤ _ := hFree o F hn hab hq u hu

/-- The affine-endpoint lower estimate at a single specified row. -/
theorem exists_belowAt_tail_of_affine_endpoints
    (W : Weights) (hW : W.admissible) {α β : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∃ c > 0, ∀ {n B : ℕ} (origin : ℤ) (D : Data 0 n B)
      (_hPos : 0 < partition W origin D) (_hUpper : D.upper = Wall.absent n)
      (_hn : 0 < n) (_hLong : 1 / (n : ℝ) ≤ α / 2)
      (base v : ℝ) (_hv : v ∈ Icc α β)
      (_hStart : base ≤ (column origin (D.start 0) : ℝ))
      (_hFinish : base + v * n ≤ (column origin (D.finish 0) : ℝ))
      (t : Fin (n + 1)) (u : ℝ) (_hu : 0 ≤ u),
      scalarEventProbability W origin D (belowAt t (base + v * t.val - 1 - u)) ≤
        C * Real.exp (-c * min (u ^ 2 / n) u) := by
  obtain ⟨C, hC, c, hc, hBelow⟩ := exists_belowLine_tail_of_affine_endpoints W hW hα (β := β)
  refine ⟨C, hC, c, hc, ?_⟩
  intro n B origin D hPos hUpper hn hLong base v hv hStart hFinish t u hu
  refine (scalarEventProbability_mono_set W origin D (E := lowerTailEvent v base (1 + u)) ?_).trans
    (hBelow origin D hPos hUpper hn hLong base v hv hStart hFinish u hu)
  intro x hx
  refine ⟨t, ?_⟩
  change (x t : ℝ) < base + v * t.val - 1 - u at hx
  linarith

end RowBridge

namespace WindowLowerTail

/-- The bridge Bernstein exponent in the two-window geometry. Here (Q) is
the cube-root lattice scale and (M) is the deviation in those units. -/
theorem bernsteinExponent {M Q n u a L U : ℝ} (hM : 0 < M) (hQ : 0 < Q)
    (hn : 0 < n) (ha : 0 < a) (hL : 0 < L) (hU : 0 < U)
    (hLength : n ≤ L * Real.sqrt M * Q ^ 2) (hDev : a * M * Q ≤ u)
    (hRange : M ≤ U * Q ^ 2) :
    min (a ^ 2 / L) (a / Real.sqrt U) * (M * Real.sqrt M) ≤
      min (u ^ 2 / n) u := by
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.2 hU
  have hM2 := Real.sq_sqrt hM.le
  have hU2 := Real.sq_sqrt hU.le
  have hM3 : 0 ≤ M * Real.sqrt M := by positivity
  have hUpp : Real.sqrt M ≤ Real.sqrt U * Q := by
    have hPos : 0 ≤ Real.sqrt U * Q := by positivity
    apply (sq_le_sq₀ hsM.le hPos).mp
    rw [hM2, mul_pow, hU2]
    exact hRange
  apply le_min
  · calc
      _ ≤ (a ^ 2 / L) * (M * Real.sqrt M) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hM3
      _ ≤ u ^ 2 / n := by
        apply (le_div_iff₀ hn).2
        have hNonneg : 0 ≤ a ^ 2 / L * (M * Real.sqrt M) := by positivity
        calc
          _ ≤ a ^ 2 / L * (M * Real.sqrt M) * (L * Real.sqrt M * Q ^ 2) :=
            mul_le_mul_of_nonneg_left hLength hNonneg
          _ = (a * M * Q) ^ 2 := by
            calc
              _ = (a ^ 2 / L * M * (L * Q ^ 2)) * Real.sqrt M ^ 2 := by ring
              _ = _ := by rw [hM2]; field_simp [hL.ne']
          _ ≤ u ^ 2 := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ a * M * Q).trans hDev)).2 hDev
  · calc
      _ ≤ (a / Real.sqrt U) * (M * Real.sqrt M) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hM3
      _ = (a * M / Real.sqrt U) * Real.sqrt M := by ring
      _ ≤ (a * M / Real.sqrt U) * (Real.sqrt U * Q) :=
        mul_le_mul_of_nonneg_left hUpp (by positivity)
      _ = a * M * Q := by field_simp
      _ ≤ u := hDev

end WindowLowerTail

end

end SixVertexJams
