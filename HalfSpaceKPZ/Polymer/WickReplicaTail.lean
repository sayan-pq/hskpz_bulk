module

public import HalfSpaceKPZ.Polymer.OConnellYorWickTailBound
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Ordered chaos tails from exponential replica estimates -/

noncomputable section

public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

/-- An exponential bound for replicated doubled tests yields a geometric
bound on every ordered coefficient of a Wick mixture. -/
theorem norm_orderedWienerCoefficient_wickMixture_le_of_replica {D : Type*}
    [MeasurableSpace D] (μ : Measure D) [IsFiniteMeasure μ] {F : D → NoiseTests}
    (hF : StronglyMeasurable F) {C B : ℝ} (hC : ∀ᵐ d ∂μ, ‖F d‖ ≤ C)
    (hReplica : (∫ u, ∫ v, Real.exp (4*⟪F u,F v⟫_ℝ) ∂μ ∂μ) ≤ B) (n : ℕ) :
    ‖orderedWienerCoefficient n (∫ d, whiteNoiseWickExpL2 (F d) ∂μ)‖ ≤
      Real.sqrt B * (1/2:ℝ)^n := by
  let G (d : D) := (2:ℝ) • F d
  have hG : StronglyMeasurable G :=
    (continuous_const_smul (2:ℝ)).comp_stronglyMeasurable hF
  have hCG : ∀ᵐ d ∂μ, ‖G d‖ ≤ 2*C := hC.mono fun d hd ↦ by
    simpa only [G,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
      mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)
  have iF := integrable_whiteNoiseWickExpL2_comp hF hC
  have iG := integrable_whiteNoiseWickExpL2_comp hG hCG
  let Z := ∫ d, whiteNoiseWickExpL2 (F d) ∂μ
  let Y := ∫ d, whiteNoiseWickExpL2 (G d) ∂μ
  have hY : ‖Y‖^2 ≤ B := by
    rw [← real_inner_self_eq_norm_sq]
    unfold Y
    rw [inner_integral_whiteNoiseWickExpL2 iG iG]
    simpa only [G,real_inner_smul_left,real_inner_smul_right,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
      using hReplica
  have hK : ‖Y‖ ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (norm_nonneg Y)]
    exact Real.sqrt_le_sqrt hY
  have hScale : orderedWienerCoefficient n Y = (2:ℝ)^n • orderedWienerCoefficient n Z := by
    unfold Y Z
    rw [orderedWienerCoefficient_integral_whiteNoiseWickExpL2 iG,
      orderedWienerCoefficient_integral_whiteNoiseWickExpL2 iF]
    simp only [G,orderedWickTest_smul,integral_smul]
  have hN := (norm_orderedWienerCoefficient_le_wickAverage iG n).trans hK
  change ‖orderedWienerCoefficient n Y‖ ≤ _ at hN
  rw [hScale,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n)] at hN
  change ‖orderedWienerCoefficient n Z‖ ≤ _
  rw [div_pow,one_pow,one_div,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hN)

end HalfSpaceKPZ.Polymer
