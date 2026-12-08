import SixVertexJams.GeometricExitSymmetry
import SixVertexJams.GeometricBoundaryEnvelope

/-! # Localization of critical boundary last-passage exits -/

namespace SixVertexJams.GeometricLPP

open Filter Set MeasureTheory Finset
open scoped ENNReal Topology

noncomputable section

def axisExitIndex {m n : ℕ} : AxisEntrance m n → ℕ
  | .inl i => i.val
  | .inr i => i.val

/-- The square entrance score centered at the tangent of the shape and
normalized by the cube-root scale before its model-dependent factor. -/
def scaledRectangleExitScore {n : ℕ} (q : ℝ) (x : Rectangle (n+1) (n+1))
    (s : AxisEntrance n n) : ℝ :=
  ((reflectedEntranceScore (gridBoundary x.1) (gridBoundary x.2.1) (gridWeight x.2.2) n n s : ℝ) -
    2*((n:ℝ)+1)*geometricMean q 0) / exitFluctuationUnit n

theorem scaledRectangleExitScore_bottom {n : ℕ} (q : ℝ) (x : Rectangle (n+1) (n+1))
    (s : Fin (n+1)) :
    scaledRectangleExitScore q x (.inl s) =
      (horizontalExitScore q (reverseBulk x.2.2) s +
        centeredGeometricBoundary (geometricMean q 0) x.1 (s.val+1) + geometricMean q 0) /
          exitFluctuationUnit n := by
  have his : s.val ≤ n := Nat.le_of_lt_succ s.isLt
  have he : ((n-s.val : ℕ) : ℝ) + (s.val : ℝ) = n := by
    exact_mod_cast Nat.sub_add_cancel his
  rw [scaledRectangleExitScore, horizontalExitScore, reflectedEntranceScore, centeredGeometricBoundary,
    interiorHeight_gridWeight_reverse x.2.2 (Nat.sub_le _ _) le_rfl]
  push_cast
  congr 1
  nlinarith only [congrArg (· * geometricMean q 0) he]

theorem scaledRectangleExitScore_left {n : ℕ} (q : ℝ) (x : Rectangle (n+1) (n+1))
    (s : Fin (n+1)) :
    scaledRectangleExitScore q x (.inr s) =
      (verticalExitScore q (reverseBulk x.2.2) s +
        centeredGeometricBoundary (geometricMean q 0) x.2.1 (s.val+1) + geometricMean q 0) /
        exitFluctuationUnit n := by
  have his : s.val ≤ n := Nat.le_of_lt_succ s.isLt
  have he : ((n-s.val : ℕ) : ℝ) + (s.val : ℝ) = n := by
    exact_mod_cast Nat.sub_add_cancel his
  rw [scaledRectangleExitScore, verticalExitScore, reflectedEntranceScore, centeredGeometricBoundary,
    interiorHeight_gridWeight_reverse x.2.2 le_rfl (Nat.sub_le _ _)]
  push_cast
  congr 1
  nlinarith only [congrArg (· * geometricMean q 0) he]

def rectangleExitEnvelopeEvent (q : ℝ) (n : ℕ) (b M : ℝ) : Set (Rectangle (n+1) (n+1)) :=
  {x | ∃ s : AxisEntrance n n, M < scaledRectangleExitScore q x s +
    b * ((axisExitIndex s : ℝ) / exitFluctuationUnit n ^ 2)^2}

private theorem bound_score_with_boundaries {n : ℕ}
    {Y : ℝ} (Xb : Fin (n+1) → ℕ) {s : Fin (n+1)}
    {X m m' D b M : ℝ} (hX : 1 ≤ X) (hm : 0 ≤ m) (hb : 0 < b)
    (hDrift : |m' - m| * X ≤ D)
    (hY : Y ≤ X*(M-b*((s.val:ℝ)/X^2)^2))
    (hB : Xb ∉ boundaryExteriorEvent m' (b/8) X M) :
    (Y + centeredGeometricBoundary m Xb (s.val+1) + m)/X +
      (b/2)*((s.val:ℝ)/X^2)^2 ≤ 2*M+b/2+D^2/(4*(b/8))+m := by
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hX2 : 1 ≤ X^2 := one_le_pow₀ hX
  have h1 := boundary_drift_absorb (k := s.val+1) Xb hX₀ (by positivity : 0 < b/8) hDrift
  have h2 : |centeredGeometricBoundary m' Xb (s.val+1)|/X ≤
      M + (b/8)*(((s.val+1 : ℕ):ℝ)/X^2)^2 := by
    refine sub_le_iff_le_add'.mp (le_of_not_gt fun H => hB ?_)
    exact ⟨s.val+1, s.isLt, by linarith only [H]⟩
  have h3 : (((s.val+1:ℕ):ℝ)/X^2)^2 ≤ 2*((s.val:ℝ)/X^2)^2 + 2 := by
    have hI : (X^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX2
    have hpos : 0 ≤ (X^2)⁻¹ := by positivity
    have hsquare : ((X^2)⁻¹)^2 ≤ 1 := by
      nlinarith only [mul_nonneg hpos (sub_nonneg.mpr hI)]
    rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
    nlinarith only [sq_nonneg ((s.val:ℝ)/X^2 - (X^2)⁻¹), hsquare]
  have h4 : m / X ≤ m := div_le_self hm hX
  have h5 : Y / X ≤ M - b*((s.val:ℝ)/X^2)^2 :=
    (div_le_iff₀ hX₀).mpr (by rw [mul_comm]; exact hY)
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ b/8)
  rw [add_div, add_div]
  nlinarith only [h1, h2, h4, h5, h6, mul_nonneg hb.le (sq_nonneg ((s.val:ℝ)/X^2))]

/-- Both rectangle boundaries may have bounded drifts on the characteristic
scale. The exit maximum then stays below a strictly downward parabola with
an exponentially tight random offset. -/
theorem eventually_rectangleExitEnvelope_le (W : Weights) (hW : W.c = W.b)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lamLeft lamRight : ℕ → ℝ) (D A : ℝ)
    (hLams : ∀ᶠ n in atTop, lamLeft n ∈ K ∧ lamRight n ∈ K)
    (hDrifts : ∀ᶠ n in atTop, ∀ lam ∈ ({lamLeft n, lamRight n} : Set ℝ),
      |geometricBoundaryMean (Real.exp (-lam)) - geometricMean q 0| * exitFluctuationUnit n ≤ D)
    (hLow : ∀ᶠ n in atTop, lowerContinuation q n (exitBlockWidth n) (A*exitFluctuationUnit n) (1/2)) :
    ∃ b c C U : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ n in atTop, ∀ M : ℝ, 1 ≤ M →
        rectangleLaw (n+1) (n+1) (ENNReal.ofReal (Real.exp (-lamLeft n)))
          (ENNReal.ofReal (Real.exp (-lamRight n))) (ENNReal.ofReal q * ENNReal.ofReal q)
          (rectangleExitEnvelopeEvent q n b (2*M+U)) ≤ ENNReal.ofReal (C*Real.exp (-c*M)) := by
  obtain ⟨b, d, H, hb, hd, hGeo⟩ := eventually_horizontalExitExteriorEvent_le hq hq₁ A hLow
  obtain ⟨C, c, hC, hc, hBoundary⟩ :=
    exists_boundaryExterior_upper W hW hK hPos (b := b/8) (by positivity)
  let U := b/2 + D^2/(4*(b/8)) + geometricMean q 0
  let F := Real.exp H / (1 - Real.exp (-d))
  have hE : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-d) := sub_pos.mpr hE
  have hF : 0 < F := div_pos (Real.exp_pos _) hden
  let r := min c 1
  have hr : 0 < r := lt_min hc zero_lt_one
  have hm : 0 ≤ geometricMean q 0 := by
    rw [geometricMean, Real.exp_zero, mul_one]
    exact div_nonneg hq.le (sub_pos.mpr hq₁).le
  have hdBulk : ENNReal.ofReal q * ENNReal.ofReal q < 1 := by
    have h := ENNReal.ofReal_lt_one.mpr hq₁
    exact (mul_le_mul_right' h.le _).trans_lt (by simpa using h)
  refine ⟨b/2, r, 2*F+2*C, U, by positivity, hr, by positivity, ?_⟩
  filter_upwards [hGeo, hLams, hDrifts] with n hBulk ⟨hLeft, hRight⟩ hD
  intro M hM
  let X := exitFluctuationUnit n
  have hX : 1 ≤ X := exitFluctuationUnit_one_le n
  let p := ENNReal.ofReal (Real.exp (-lamLeft n))
  let v := ENNReal.ofReal (Real.exp (-lamRight n))
  let a := ENNReal.ofReal q * ENNReal.ofReal q
  let μ := rectangleLaw (n+1) (n+1) p v a
  let β := geometricBulkLaw (n+1) (n+1) a
  let E := horizontalExitExteriorEvent q n 0 b M
  let E1 := (fun x : Rectangle (n+1) (n+1) => reverseBulk x.2.2) ⁻¹' E
  let E2 := (fun x : Rectangle (n+1) (n+1) => transposeBulk (reverseBulk x.2.2)) ⁻¹' E
  let B1 := boundaryExteriorEvent (n := n+1) (geometricBoundaryMean (Real.exp (-lamLeft n))) (b/8) X M
  let B2 := boundaryExteriorEvent (n := n+1) (geometricBoundaryMean (Real.exp (-lamRight n))) (b/8) X M
  let E3 := (fun x : Rectangle (n+1) (n+1) => x.1) ⁻¹' B1
  let E4 := (fun x : Rectangle (n+1) (n+1) => x.2.1) ⁻¹' B2
  have hp : p < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hPos hLeft)))
  have hv : v < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hPos hRight)))
  letI := isProbabilityMeasure_geometricVectorLaw (n+1) hp
  letI := isProbabilityMeasure_geometricVectorLaw (n+1) hv
  letI : IsProbabilityMeasure β := isProbabilityMeasure_geometricBulkLaw (n+1) (n+1) hdBulk
  have hm1 : μ.map (fun x => x.1) = geometricVectorLaw (n+1) p := by
    rw [show μ = _ from rectangleLaw_eq_prod (n+1) (n+1) hp hv hdBulk,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hm2 : μ.map (fun x => x.2.1) = geometricVectorLaw (n+1) v := by
    change μ.map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd,
      show μ = _ from rectangleLaw_eq_prod (n+1) (n+1) hp hv hdBulk,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hm3 : μ.map (fun x => x.2.2) = β := by
    change μ.map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd,
      show μ = _ from rectangleLaw_eq_prod (n+1) (n+1) hp hv hdBulk,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have he3 : μ E3 = geometricVectorLaw (n+1) p B1 := by
    change μ (_ ⁻¹' B1) = _
    rw [← Measure.map_apply (measurable_of_countable _) (Set.to_countable B1).measurableSet, hm1]
  have he4 : μ E4 = geometricVectorLaw (n+1) v B2 := by
    change μ (_ ⁻¹' B2) = _
    rw [← Measure.map_apply (measurable_of_countable _) (Set.to_countable B2).measurableSet, hm2]
  have hmRev : μ.map (fun x => reverseBulk x.2.2) = β := by
    change μ.map (reverseBulk ∘ (fun x => x.2.2)) = _
    rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hm3,
      geometricBulkLaw_map_reverse _ _ hdBulk]
  have hmTrans : μ.map (fun x => transposeBulk (reverseBulk x.2.2)) = β := by
    change μ.map (transposeBulk ∘ (fun x => reverseBulk x.2.2)) = _
    rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hmRev,
      geometricBulkLaw_map_transpose _ _ hdBulk]
  have he1 : μ E1 = β E := by
    change μ (_ ⁻¹' E) = _
    rw [← Measure.map_apply (measurable_of_countable _) (Set.to_countable E).measurableSet, hmRev]
  have he2 : μ E2 = β E := by
    change μ (_ ⁻¹' E) = _
    rw [← Measure.map_apply (measurable_of_countable _) (Set.to_countable E).measurableSet, hmTrans]
  have hSubset : rectangleExitEnvelopeEvent q n (b/2) (2*M+U) ⊆ (E1 ∪ E2) ∪ (E3 ∪ E4) := by
    intro x hx
    by_contra hn
    have H1 : x ∉ E1 := fun h => hn (Or.inl (Or.inl h))
    have H2 : x ∉ E2 := fun h => hn (Or.inl (Or.inr h))
    have H3 : x ∉ E3 := fun h => hn (Or.inr (Or.inl h))
    have H4 : x ∉ E4 := fun h => hn (Or.inr (Or.inr h))
    obtain ⟨s, hs⟩ := hx
    cases s with
    | inl s =>
      have hY : horizontalExitScore q (reverseBulk x.2.2) s ≤
          X*(M-b*((s.val:ℝ)/X^2)^2) := le_of_not_ge fun h => H1
        ⟨s.val, Nat.le_of_lt_succ s.isLt, by simp, h⟩
      exact hs.not_ge (by
        rw [scaledRectangleExitScore_bottom]
        simpa only [axisExitIndex, X, U, add_assoc] using
          bound_score_with_boundaries x.1 hX hm hb (hD _ (by simp)) hY H3)
    | inr s =>
      have hY : verticalExitScore q (reverseBulk x.2.2) s ≤ X*(M-b*((s.val:ℝ)/X^2)^2) := by
        rw [verticalExitScore_eq_horizontal_transpose]
        exact le_of_not_ge fun h => H2 ⟨s.val, Nat.le_of_lt_succ s.isLt, by simp, h⟩
      exact hs.not_ge (by
        rw [scaledRectangleExitScore_left]
        simpa only [axisExitIndex, X, U, add_assoc] using
          bound_score_with_boundaries x.2.1 hX hm hb (hD _ (by simp)) hY H4)
  have hB : β E ≤ ENNReal.ofReal (F * Real.exp (-r*M)) := by
    have h := hBulk 0 M
    have he : ENNReal.ofReal (Real.exp (H - M - d*(0:ℝ))) *
        (1 - ENNReal.ofReal (Real.exp (-d)))⁻¹ = ENNReal.ofReal (F * Real.exp (-M)) := by
      simp only [mul_zero, sub_zero]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _),
        ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hden]
      congr 1
      dsimp only [F]
      rw [show H - M = H + (-M) by ring, Real.exp_add]
      ring
    have he' : Real.exp (-M) ≤ Real.exp (-r*M) := by
      apply Real.exp_le_exp.mpr
      have hr' : r ≤ 1 := min_le_right _ _
      nlinarith only [mul_le_mul_of_nonneg_right hr' (zero_le_one.trans hM)]
    exact (by simpa only [Nat.cast_zero] using h : β E ≤ _).trans (he.le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he' hF.le)))
  have hC' : ENNReal.ofReal (C*Real.exp (-c*M)) ≤ ENNReal.ofReal (C*Real.exp (-r*M)) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hr' : r ≤ c := min_le_left _ _
    nlinarith only [mul_le_mul_of_nonneg_right hr' (zero_le_one.trans hM)]
  have h1 := (hBoundary _ hLeft (n+1) X M hX hM).trans hC'
  have h2 := (hBoundary _ hRight (n+1) X M hX hM).trans hC'
  change μ _ ≤ _
  refine (measure_mono hSubset).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
  rw [he1, he2, he3, he4]
  refine (add_le_add (add_le_add hB hB) (add_le_add h1 h2)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end

end SixVertexJams.GeometricLPP
