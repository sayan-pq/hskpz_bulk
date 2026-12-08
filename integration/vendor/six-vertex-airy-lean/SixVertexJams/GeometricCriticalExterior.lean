import SixVertexJams.GeometricCriticalFromOneTime
import SixVertexJams.GeometricLPPMeshLaws

/-! # Removing the compact truncation of the geometric exit maximum -/

namespace SixVertexJams.GeometricLPP

open Filter Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

theorem axisExitIndex_add_one_eq_exitIndex {n : ℕ} (a : AxisEntrance n n) :
    axisExitIndex a + 1 = exitIndex a := by cases a <;> rfl

theorem geometricEdgeVertical_eq_unit_mul (q : ℝ) (n : ℕ) :
    geometricEdgeVertical q (n+1) = geometricCubicScale q * exitFluctuationUnit n := by
  simp only [geometricEdgeVertical, exitFluctuationUnit, Nat.cast_add, Nat.cast_one]

theorem geometricEdgeHorizontal_eq_unit_pow (q : ℝ) (n : ℕ) :
    geometricEdgeHorizontal q (n+1) = 2*geometricHorizontalScale q * exitFluctuationUnit n^2 := by
  simp only [geometricEdgeHorizontal, exitFluctuationUnit, Nat.cast_add, Nat.cast_one]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem scaledRectangleExitScore_eq_centered_reflection {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (x : Rectangle (n+1) (n+1)) (a : AxisEntrance n n) :
    scaledRectangleExitScore q x a =
      geometricCubicScale q * centeredExitScore q (reflectBulkOnly (n+1) (n+1) x) a := by
  let X := exitFluctuationUnit n
  let χ := geometricCubicScale q
  let R := reflectBulkOnly (n+1) (n+1) x
  have hχ : 0 < χ := geometricCubicScale_pos hq hq₁
  have hX : 0 < X := zero_lt_one.trans_le (exitFluctuationUnit_one_le n)
  have h : reflectedEntranceScore (gridBoundary x.1) (gridBoundary x.2.1)
      (gridWeight x.2.2) n n a = exitBoundaryHeight R.1 R.2.1 a + exitBulkHeight R.2.2 a := by
    cases a with
    | inl s =>
      simp only [reflectedEntranceScore, exitBoundaryHeight, exitBulkHeight, Sum.elim_inl]
      change gridBoundary x.1 (s.val+1) + _ =
        gridBoundary x.1 (s.val+1) + interiorHeight (gridWeight (reverseBulk x.2.2)) (n-s.val) n
      rw [interiorHeight_gridWeight_reverse x.2.2 (Nat.sub_le _ _) le_rfl]
    | inr s =>
      simp only [reflectedEntranceScore, exitBoundaryHeight, exitBulkHeight, Sum.elim_inr]
      change gridBoundary x.2.1 (s.val+1) + _ =
        gridBoundary x.2.1 (s.val+1) + interiorHeight (gridWeight (reverseBulk x.2.2)) n (n-s.val)
      rw [interiorHeight_gridWeight_reverse x.2.2 le_rfl (Nat.sub_le _ _)]
  rw [centeredExitScore_eq, geometricEdgeVertical_eq_unit_mul, scaledRectangleExitScore,
    h, Nat.cast_add, geometricMean_zero_eq_boundary]
  change ((exitBoundaryHeight R.1 R.2.1 a : ℝ) + (exitBulkHeight R.2.2 a : ℝ) -
    2 * (n+1:ℝ) * geometricBoundaryMean q) / X =
    χ * (((exitBoundaryHeight R.1 R.2.1 a : ℝ) + (exitBulkHeight R.2.2 a : ℝ) -
      (n+1:ℝ)*geometricDiagonalSpeed q) / (χ*X))
  unfold geometricDiagonalSpeed geometricBoundaryMean
  field_simp [hχ.ne', hX.ne', (sub_pos.mpr hq₁).ne']

def criticalExteriorExitEvent (q : ℝ) (n : ℕ) (T z : ℝ) : Set (Rectangle (n+1) (n+1)) :=
  {x | ∃ a : AxisEntrance n n, T ≤ |exitTime q n a| ∧ z < centeredExitScore q x a}

/-- The exterior contribution vanishes uniformly in the square size as
the compact window grows. The event is expressed in the same unreflected
score and time conventions as the mesh laws. -/
theorem criticalRectangleLaw_exterior_small_of_oneTimeBulkExitLimit
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {hd : ENNReal.ofReal q * ENNReal.ofReal q < 1}
    (hWeak : HasOneTimeBulkExitLimit q hd) (rL rR z : ℝ) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ T > 0, ∀ᶠ n in atTop,
      (criticalRectangleLaw q hq hq₁ rL rR n : Measure (Rectangle (n+1) (n+1)))
        (criticalExteriorExitEvent q n T z) ≤ ε := by
  obtain ⟨A, _, hLow⟩ := exists_eventually_lowerContinuation_at_blockWidth hq hq₁ hWeak
    (show (1/2 : ℝ≥0∞) < 1 by norm_num)
  obtain ⟨b, c, C, U, hb, hc, _, hBound⟩ :=
    eventually_criticalRectangle_exitEnvelope_le geometricWalkWeights rfl hq hq₁ rL rR A hLow
  intro ε hε
  have hExp : Tendsto (fun M : ℝ => ENNReal.ofReal (C * Real.exp (-c*M))) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).mpr tendsto_id)
    simpa only [ENNReal.ofReal_zero, mul_zero, Function.comp_apply] using ENNReal.tendsto_ofReal (ht.const_mul C)
  obtain ⟨M, hM, hErr⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hExp.eventually (Iio_mem_nhds hε))).exists
  let Υ := 2*geometricHorizontalScale q
  let χ := geometricCubicScale q
  have hΥ : 0 < Υ := mul_pos (by norm_num) (geometricHorizontalScale_pos hq hq₁)
  have hχ : 0 < χ := geometricCubicScale_pos hq hq₁
  obtain ⟨K,hK⟩ := exists_nat_gt ((2*M+U-χ*z)/b+1)
  let T := ((K:ℝ)+1)/Υ
  have hT : 0 < T := by positivity
  refine ⟨T,hT,?_⟩
  have hn : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hh (r : ℝ) : ∀ᶠ n in atTop,
      Real.exp (-geometricBoundaryTilt q r (n+1)) = q * Real.exp (geometricEdgeTilt q r (n+1)) :=
    hn.eventually (eventually_geometricBoundaryTilt_exact hq hq₁ r)
  filter_upwards [hBound, hh rL, hh rR] with n hBoundN hl hr
  let E := criticalExteriorExitEvent q n T z
  let F := rectangleExitEnvelopeEvent q n b (2*M+U)
  let μ := rectangleLaw (n+1) (n+1)
    (ENNReal.ofReal (criticalBoundaryHeightParam q rL (n+1)))
    (ENNReal.ofReal (criticalBoundaryHeightParam q rR (n+1)))
    (ENNReal.ofReal q*ENNReal.ofReal q)
  have hMeasure : (criticalRectangleLaw q hq hq₁ rL rR n : Measure (Rectangle (n+1) (n+1))) = μ := by
    change rectangleLaw (n+1) (n+1) (ENNReal.ofReal (Real.exp (-geometricBoundaryTilt q rL (n+1))))
      (ENNReal.ofReal (Real.exp (-geometricBoundaryTilt q rR (n+1)))) (diagonalBulkParameter q) = μ
    rw [hl,hr]
    rfl
  rw [hMeasure]
  have hSub : reflectBulkOnly (n+1) (n+1) ⁻¹' E ⊆ F := by
    intro x hx
    obtain ⟨a,ha,hz⟩ := hx
    refine ⟨a,?_⟩
    let X := exitFluctuationUnit n
    have hX : 1 ≤ X := exitFluctuationUnit_one_le n
    have hX₂ : 1 ≤ X^2 := one_le_pow₀ hX
    have hXin : 0 < X^2 := zero_lt_one.trans_le hX₂
    have hEq := abs_exitTime hq hq₁ n a
    rw [geometricEdgeHorizontal_eq_unit_pow] at hEq
    change T ≤ |exitTime q n a| at ha
    rw [hEq] at ha
    have hA : (K:ℝ)+1 ≤ (exitIndex a : ℝ)/X^2 := by
      change ((K:ℝ)+1)/Υ ≤ (exitIndex a : ℝ)/(Υ * X^2) at ha
      apply (div_le_div_iff_of_pos_right hΥ).mp
      calc
        _ ≤ (exitIndex a : ℝ)/(Υ * X^2) := ha
        _ = (exitIndex a : ℝ) / X^2 / Υ := by rw [div_div, mul_comm (X^2)]
    rw [← axisExitIndex_add_one_eq_exitIndex, Nat.cast_add, Nat.cast_one, add_div, one_div] at hA
    have hAxis : (K:ℝ) ≤ (axisExitIndex a : ℝ)/X^2 := by
      linarith only [hA,inv_le_one_of_one_le₀ hX₂]
    have hsquare := pow_le_pow_left₀ (show 0 ≤ (K:ℝ) by positivity) hAxis 2
    have hK' : (K:ℝ) ≤ (K:ℝ)^2 := by
      cases K with
      | zero => norm_num
      | succ K =>
        have h1 : 1 ≤ (K.succ:ℝ) := by exact_mod_cast Nat.succ_pos K
        nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ (K.succ:ℝ) by positivity)]
    have hK'' : 2*M+U-χ*z < b*(K:ℝ) := by
      have hK0 := (div_lt_iff₀ hb).mp (show (2*M+U-χ*z)/b < (K:ℝ) by linarith)
      nlinarith only [hK0]
    have hScore : χ*z < scaledRectangleExitScore q x a := by
      rw [scaledRectangleExitScore_eq_centered_reflection hq hq₁]
      exact mul_lt_mul_of_pos_left hz hχ
    change 2*M+U < scaledRectangleExitScore q x a + b*((axisExitIndex a:ℝ)/X^2)^2
    have hCurve := mul_le_mul_of_nonneg_left (hK'.trans hsquare) hb.le
    linarith only [hCurve,hScore,hK'']
  have hMeas : MeasurableSet E := (Set.to_countable E).measurableSet
  have hRef : μ.map (reflectBulkOnly (n+1) (n+1)) = μ := rectangleLaw_map_reflectBulkOnly _ _ _ _ _
  change μ E ≤ _
  rw [← hRef, Measure.map_apply (measurable_of_countable _) hMeas]
  exact (measure_mono hSub).trans ((hBoundN M hM).trans hErr.le)

end

end SixVertexJams.GeometricLPP
