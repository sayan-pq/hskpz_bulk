import SixVertexJams.GeometricBulkExitLower

/-! # Lower quantiles for the fresh part of a mesh continuation -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

/-- The standard single-block choice has width at most twice the
characteristic horizontal scale without its model-dependent factor. -/
theorem exitBlockWidth_le_twice_unit_sq (n : ℕ) :
    (exitBlockWidth n : ℝ) ≤ 2 * exitFluctuationUnit n ^ 2 := by
  let X := exitFluctuationUnit n
  have h := Nat.ceil_lt_add_one (sq_nonneg X)
  have hX := one_le_pow₀ (exitFluctuationUnit_one_le n) (n := 2)
  change (exitBlockWidth n : ℝ) ≤ 2*X^2
  unfold exitBlockWidth
  linarith only [h, hX]

theorem exists_eventually_lowerContinuation_at_blockWidth
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {hd : ENNReal.ofReal q * ENNReal.ofReal q < 1} (hWeak : HasOneTimeBulkExitLimit q hd)
    {p : ℝ≥0∞} (hp : p < 1) :
    ∃ A ≥ 0, ∀ᶠ n in atTop, lowerContinuation q n (exitBlockWidth n)
      (A * exitFluctuationUnit n) p :=
  exists_eventually_lowerContinuation_of_oneTimeBulkExitLimit hq hq₁ hWeak exitBlockWidth
    (by norm_num : (0:ℝ) < 2) (Eventually.of_forall exitBlockWidth_le_twice_unit_sq) hp

theorem centeredRectangularBulkLaw_transpose (q s : ℝ) (M N : ℕ)
    (hM : 0 < M) (hN : 0 < N) {d : ℝ≥0∞} (hd : d < 1) :
    centeredRectangularBulkLaw q s M N d = centeredRectangularBulkLaw q s N M d := by
  have h : (centeredRectangularBulk q s : (Fin N → Fin M → ℕ) → ℝ) =
      (centeredRectangularBulk q s : (Fin M → Fin N → ℕ) → ℝ) ∘ transposeBulk := by
    funext w
    dsimp only [centeredRectangularBulk, Function.comp_apply]
    rw [interiorHeight_gridWeight_transpose w (by omega) (by omega), add_comm (M:ℝ) N]
  unfold centeredRectangularBulkLaw
  rw [h, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    geometricBulkLaw_map_transpose _ _ hd]

private theorem centeredRectangularBulkLaw_lower_of_continuation
    (q S C U : ℝ) (n k L : ℕ) (hk : k ≤ L) (hS : 0 < S) (hU : U ≤ C*S)
    {p : ℝ≥0∞} (hLow : lowerContinuation q n L U p) :
    p ≤ centeredRectangularBulkLaw q S (n+k+1) (n+1) (ENNReal.ofReal q * ENNReal.ofReal q) (Ici (-C)) := by
  rw [centeredRectangularBulkLaw, Measure.map_apply (measurable_of_countable _) measurableSet_Ici]
  refine (hLow k hk).trans (measure_mono ?_)
  intro w hw
  change -U ≤ (interiorHeight (gridWeight w) (n+k) n : ℝ) -
    ((n+k+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0 at hw
  change -C ≤ centeredRectangularBulk q S w
  unfold centeredRectangularBulk
  rw [le_div_iff₀ hS, Nat.add_sub_cancel, Nat.add_sub_cancel,
    ← geometricMean_zero_eq_boundary, Nat.cast_add, neg_mul]
  simpa only [Nat.cast_add] using (neg_le_neg hU).trans hw

/-- Rounding a target toward the origin increases the fresh rectangle
width by one plus the change in exit index. -/
def RoundedExitMesh.continuationGap {n m : ℕ} (mesh : RoundedExitMesh n m) (a : AxisEntrance n n) : ℕ :=
  exitIndex a - exitIndex (mesh.target a) + 1

/-- A fresh continuation succeeds with the ordinary lower quantile at its
own smaller scale. Its required budget in the old normalization is the
ratio of the two scales. -/
theorem RoundedExitMesh.continuation_lower_of_continuation {n m : ℕ}
    (mesh : RoundedExitMesh n m) (hm : n < m) (a : AxisEntrance n n)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) {C U : ℝ} (L : ℕ)
    (hGap : mesh.continuationGap a ≤ L)
    (hBudget : U ≤ C * geometricEdgeVertical q (n+1))
    {p : ℝ≥0∞} (hLow : lowerContinuation q (m-n-1) L U p) :
    p ≤ freshCellLaw (n+1) (m+1) (ENNReal.ofReal q * ENNReal.ofReal q)
      {post | -C ≤ mesh.centeredContinuation hm q post a} := by
  let d := ENNReal.ofReal q * ENNReal.ofReal q
  let k := mesh.continuationGap a
  let ℓ := m-n-1
  let S := geometricEdgeVertical q (n+1)
  have hQ := ENNReal.ofReal_lt_one.mpr hq₁
  have hd : d < 1 := (mul_le_mul_right' hQ.le _).trans_lt (by simpa using hQ)
  have hh : m-n = ℓ+1 := by dsimp only [ℓ]; omega
  have hc : 0 < S := geometricEdgeVertical_pos hq hq₁ (Nat.succ_pos n)
  have hB := centeredRectangularBulkLaw_lower_of_continuation q S C U ℓ k L hGap hc hBudget hLow
  change p ≤ freshCellLaw (n+1) (m+1) d
    ((fun post => mesh.centeredContinuation hm q post a) ⁻¹' Ici (-C))
  rw [← Measure.map_apply (measurable_of_countable _) measurableSet_Ici]
  cases a with
  | inl a =>
    have ht := mesh.left_le a
    have he : m - (mesh.left a).val - (n - a.val) + 1 = ℓ + k + 1 := by
      dsimp only [ℓ, k, RoundedExitMesh.continuationGap, RoundedExitMesh.target,
        exitIndex, Sum.map_inl, Sum.elim_inl]
      omega
    rw [mesh.map_centeredContinuation_left hm q a hd, he, hh]
    exact hB
  | inr a =>
    have ht := mesh.right_le a
    have he : m - (mesh.right a).val - (n - a.val) + 1 = ℓ + k + 1 := by
      dsimp only [ℓ, k, RoundedExitMesh.continuationGap, RoundedExitMesh.target,
        exitIndex, Sum.map_inr, Sum.elim_inr]
      omega
    rw [mesh.map_centeredContinuation_right hm q a hd, he, hh,
      centeredRectangularBulkLaw_transpose _ _ _ _ (by omega) (by omega) hd]
    exact hB

end

end SixVertexJams.GeometricLPP
