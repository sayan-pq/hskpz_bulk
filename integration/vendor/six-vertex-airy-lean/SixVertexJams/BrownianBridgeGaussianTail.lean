import SixVertexJams.BrownianBridge
import SixVertexJams.BrownianSupTail

/-!
# Gaussian sup-norm tails for Brownian bridges
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- Optimize the exponential parameter in the dyadic Brownian norm bound. -/
theorem exists_brownianUnitMeasure_gaussianTail :
    ∃ C > 0, ∀ R ≥ 0,
      brownianUnitMeasure {f : UnitPath | brownianUnitNormScale * R < ‖f‖} ≤
        ENNReal.ofReal (C * Real.exp (-(R ^ 2) / 2)) := by
  let D := 1 + (1 - expLevelRatio 3)⁻¹
  have hD₁ : 0 < 1 - expLevelRatio 3 := tsub_pos_of_lt (expLevelRatio_lt_one le_rfl)
  have hD : D ≠ ∞ := (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.inv_lt_top.mpr hD₁⟩).ne
  let C := max (2 * D.toReal) (Real.exp (9 / 2))
  have hC : 0 < C := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro R hR
  by_cases h : 3 ≤ R
  · have hθ : expLevelRatio R ≤ expLevelRatio 3 := by
      unfold expLevelRatio
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (by linarith only [h]))) 2
    have hInv : (1 - expLevelRatio R)⁻¹ ≤ (1 - expLevelRatio 3)⁻¹ :=
      ENNReal.inv_le_inv.mpr (tsub_le_tsub_left hθ 1)
    have hP : 1 + (1 - expLevelRatio R)⁻¹ ≤ D := add_le_add_right hInv _
    have hK := brownianUnitMeasure_norm_tail h (by linarith only [h] : 1 ≤ R)
    rw [show R ^ 2 / 2 - R * R = -(R ^ 2) / 2 by ring] at hK
    refine hK.trans ((mul_le_mul_right hP _).trans ?_)
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal <| calc
      _ = (2 * D.toReal) * Real.exp (-(R ^ 2) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  have hRSq : R ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ hR (le_of_not_ge h) _
  have hP : 1 ≤ C * Real.exp (-(R ^ 2) / 2) := by
    calc
      _ ≤ Real.exp (9 / 2) * Real.exp (-(R ^ 2) / 2) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        linarith only [hRSq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hM := measure_mono (μ := brownianUnitMeasure)
    (subset_univ {f : UnitPath | brownianUnitNormScale * R < ‖f‖})
  rw [measure_univ] at hM
  exact hM.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hP)

theorem norm_bridgeFromBrownian_le (p : UnitPath) : ‖bridgeFromBrownian p‖ ≤ 2 * ‖p‖ := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2 * ‖p‖)).mpr
  intro t
  rw [bridgeFromBrownian_apply, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg t.property.1]
  have h₁ : |p t| ≤ ‖p‖ := ContinuousMap.norm_coe_le_norm p t
  have h₂ : |p unitTimeOne| ≤ ‖p‖ := ContinuousMap.norm_coe_le_norm p unitTimeOne
  exact (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans h₂)).trans_eq (by ring)

/-- A centered unit bridge has Gaussian sup-norm tails. -/
theorem exists_brownianUnitBridgeMeasure_gaussianTail :
    ∃ C > 0, ∃ c > 0, ∀ R ≥ 0, brownianUnitBridgeMeasure {f : UnitPath | R < ‖f‖} ≤
      ENNReal.ofReal (C * Real.exp (-c * R ^ 2)) := by
  obtain ⟨C, hC, hTail⟩ := exists_brownianUnitMeasure_gaussianTail
  let S := brownianUnitNormScale
  have hS : 0 < S := brownianUnitNormScale_pos
  let c := 1 / (8 * S ^ 2)
  refine ⟨C, hC, c, by positivity, ?_⟩
  intro R hR
  let r := R / (2 * S)
  have hr : 0 ≤ r := div_nonneg hR (by positivity)
  have hM : MeasurableSet {f : UnitPath | R < ‖f‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  rw [brownianUnitBridgeMeasure, Measure.map_apply continuous_bridgeFromBrownian.measurable hM]
  have hP : bridgeFromBrownian ⁻¹' {f : UnitPath | R < ‖f‖} ⊆
      {f : UnitPath | S * r < ‖f‖} := by
    intro f hf
    have he : S * r = R / 2 := by unfold r; field_simp [hS.ne']
    change R < ‖bridgeFromBrownian f‖ at hf
    change S * r < ‖f‖
    rw [he, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    simpa only [mul_comm] using hf.trans_le (norm_bridgeFromBrownian_le f)
  have h := (measure_mono hP).trans (hTail r hr)
  have he : -(r ^ 2) / 2 = -c * R ^ 2 := by unfold r c; ring
  rwa [he] at h

end

end SixVertexJams.Brownian
