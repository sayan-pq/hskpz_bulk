import AggarwalHuang.DysonSignedGraphResiduePointExpansion
import AggarwalHuang.DysonCombinedCrossMeasurable

/-! # The far-inner graph factor keeps only the two outer local residue poles -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1200000

theorem measurable_dysonSignedOriginalGraphResiduePointKernel {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t a b cL : ℝ) (e f₁ f₂ : Bool) :
    Measurable (fun p : ℂ × (ℂ × ℂ) =>
      dysonSignedOriginalGraphResiduePointKernel x G t a b cL p.1 p.2.1 p.2.2 e f₁ f₂) := by
  have hW := (continuous_dysonConjugateIf e).measurable.comp (measurable_fst : Measurable (fun p : ℂ × (ℂ × ℂ) => p.1))
  have hZ₁ := (continuous_dysonConjugateIf f₁).measurable.comp (measurable_snd.fst : Measurable (fun p : ℂ × (ℂ × ℂ) => p.2.1))
  have hZ₂ := (continuous_dysonConjugateIf f₂).measurable.comp (measurable_snd.snd : Measurable (fun p : ℂ × (ℂ × ℂ) => p.2.2))
  have hA := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have hB := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hR := (measurable_gaussianTwoPoleResidueDifference G (dysonStartingPolynomial x) t b cL).comp (hZ₁.prodMk hZ₂)
  unfold dysonSignedOriginalGraphResiduePointKernel dysonOriginalGraphResiduePointKernel
  exact (((hB.comp hZ₁).mul (hA.comp hZ₂)).inv.mul
    ((hA.comp hW).div ((hW.sub hZ₁).mul (hW.sub hZ₂)))).mul hR

theorem reciprocal_pair_le_half_sum_squares {a b : ℝ} :
    a⁻¹*b⁻¹ ≤ (a⁻¹^2+b⁻¹^2)/2 := by
  nlinarith only [sq_nonneg (a⁻¹-b⁻¹)]

theorem norm_signed_graph_residue_analytic_point_le_outer_bound {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t a b : ℝ) {ρ A B K : ℝ} (hρ : 0 < ρ)
    {w z₁ z₂ : ℂ} (hw : 0 ≤ w.im) (hz₁ : ρ ≤ z₁.im) (hz₂ : ρ ≤ z₂.im)
    (hW₁ : w ≠ z₁) (hW₂ : w ≠ z₂)
    (hA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hB : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ B)
    (hK : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ K)
    (e f₁ f₂ : Bool) :
    ‖dysonSignedGraphResidueAnalyticPointKernel x G t a b w z₁ z₂ e f₁ f₂‖ ≤
      A*(B+(1+K)/ρ)*(‖w-z₁‖⁻¹*‖w-z₂‖⁻¹) := by
  have hAN : 0 ≤ A := (norm_nonneg _).trans hA
  have hBN : 0 ≤ B := (norm_nonneg _).trans hB
  have hKN : 0 ≤ K := (norm_nonneg _).trans hK
  have hGauge : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf e w)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf f₂ z₂)‖ ≤ A := by
    rw [norm_gaussian_ratio_dysonConjugateIf];exact hA
  have hDD : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b
      (dysonConjugateIf f₁ z₁) (dysonConjugateIf f₂ z₂)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₁ z₁)‖ ≤ B+(1+K)/ρ := by
    by_cases hSame : f₁=f₂
    · subst f₂
      rw [norm_gaussian_dd_ratio_same_dysonConjugateIf]
      exact hB.trans (le_add_of_nonneg_right (by positivity))
    · have hD := height_le_norm_sub_different_dysonConjugateIf hρ.le hz₁ hz₂ hSame
      have hNe : dysonConjugateIf f₁ z₁ ≠ dysonConjugateIf f₂ z₂ :=
        sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt (hρ.trans_le hD)))
      have hF := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b (dysonConjugateIf f₁ z₁)
        (fun i => dysonConjugateIf_ne_real_of_upper (hρ.trans_le hz₁) f₁ (x i))
      have hRatio : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₂ z₂)/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₁ z₁)‖ ≤ K := by
        rw [norm_gaussian_ratio_dysonConjugateIf];exact hK
      exact ((norm_gaussian_dd_div_le_of_ratio x t b hNe hF hRatio).trans
        (div_le_div_of_nonneg_left (by linarith only [hKN] : 0 ≤ 1+K) hρ hD)).trans
          (le_add_of_nonneg_left hBN)
  have hPoint := norm_dysonGraphResidueAnalyticPointKernel_le x G t a b _ _ _ hGauge hDD
  have hPairs := mul_le_mul (inv_norm_sub_dysonConjugateIf_le hw (hρ.le.trans hz₁) hW₁ e f₁)
    (inv_norm_sub_dysonConjugateIf_le hw (hρ.le.trans hz₂) hW₂ e f₂) (by positivity) (by positivity)
  exact hPoint.trans (mul_le_mul_of_nonneg_left hPairs (by positivity : 0 ≤ A*(B+(1+K)/ρ)))

def graphCutPoleWeight (G : VerticalGraph) (z₁ z₂ : ℂ) : ℝ :=
  if verticalGraphCutValue G z₁-verticalGraphCutValue G z₂ ≠ 0 then ‖z₁-z₂‖⁻¹ else 0

theorem graphCutPoleWeight_nonneg (G : VerticalGraph) (z₁ z₂ : ℂ) :
    0 ≤ graphCutPoleWeight G z₁ z₂ := by unfold graphCutPoleWeight;split_ifs <;> positivity

theorem norm_signed_graph_residue_jump_point_le_outer_cut {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (hEven : ∀ y,(G.path (-y)).re=(G.path y).re)
    (t a b : ℝ) {A K : ℝ} {w z₁ z₂ : ℂ}
    (hw : 0 ≤ w.im) (hz₁ : 0 ≤ z₁.im) (hz₂ : 0 ≤ z₂.im)
    (hW₁ : w ≠ z₁) (hW₂ : w ≠ z₂)
    (hA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hK : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ K)
    (e f₁ f₂ : Bool) :
    ‖dysonSignedGraphResidueJumpPointKernel x G t a b w z₁ z₂ e f₁ f₂‖ ≤
      A*K*(‖w-z₁‖⁻¹*‖w-z₂‖⁻¹)*graphCutPoleWeight G z₁ z₂ := by
  by_cases hCut : verticalGraphCutValue G z₁-verticalGraphCutValue G z₂ ≠ 0
  · have h₁₂ : z₁ ≠ z₂ := by
      intro he
      rw [he,sub_self] at hCut
      exact hCut rfl
    simpa only [graphCutPoleWeight,if_pos hCut,mul_assoc] using
      norm_signed_graph_residue_jump_point_le x G t a b hw hz₁ hz₂ hW₁ hW₂ h₁₂ hA hK e f₁ f₂
  · have hEq := sub_eq_zero.mp (not_ne_iff.mp hCut)
    rw [dysonSignedGraphResidueJumpPointKernel_eq_zero_of_cut_eq x G hEven t a b w z₁ z₂ e f₁ f₂ hEq,
      norm_zero,graphCutPoleWeight,if_neg hCut,mul_zero]

theorem norm_signed_graph_residue_sum_le_outer_bound {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (hEven : ∀ y,(G.path (-y)).re=(G.path y).re)
    (t a b : ℝ) {ρ A B K : ℝ} (hρ : 0 < ρ)
    {w z₁ z₂ : ℂ} (hw : 0 ≤ w.im) (hz₁ : ρ ≤ z₁.im) (hz₂ : ρ ≤ z₂.im)
    (hW₁ : w ≠ z₁) (hW₂ : w ≠ z₂)
    (hA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hB : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ B)
    (hK : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ K)
    (e f₁ f₂ : Bool) :
    ‖dysonSignedGraphResidueAnalyticPointKernel x G t a b w z₁ z₂ e f₁ f₂+
      dysonSignedGraphResidueJumpPointKernel x G t a b w z₁ z₂ e f₁ f₂‖ ≤
      A*(‖w-z₁‖⁻¹*‖w-z₂‖⁻¹)*(B+(1+K)/ρ+K*graphCutPoleWeight G z₁ z₂) := by
  have hA₀ := norm_signed_graph_residue_analytic_point_le_outer_bound x G t a b hρ hw hz₁ hz₂ hW₁ hW₂ hA hB hK e f₁ f₂
  have hJ₀ := norm_signed_graph_residue_jump_point_le_outer_cut x G hEven t a b hw
    (hρ.le.trans hz₁) (hρ.le.trans hz₂) hW₁ hW₂ hA hK e f₁ f₂
  exact (norm_add_le _ _).trans ((add_le_add hA₀ hJ₀).trans_eq (by ring))


theorem norm_signed_original_graph_residue_point_le_outer_bound {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (hEven : ∀ y,(G.path (-y)).re=(G.path y).re)
    (t a b cL : ℝ) {ρ A B K : ℝ} (hρ : 0 < ρ)
    {w z₁ z₂ : ℂ} (hw : 0 ≤ w.im) (hz₁ : ρ ≤ z₁.im) (hz₂ : ρ ≤ z₂.im)
    (hW₁ : w ≠ z₁) (hW₂ : w ≠ z₂) (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re)
    (hA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hB : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ B)
    (hK : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ K)
    (e f₁ f₂ : Bool) :
    ‖dysonSignedOriginalGraphResiduePointKernel x G t a b cL w z₁ z₂ e f₁ f₂‖ ≤
      2*Real.pi*A*(‖w-z₁‖⁻¹*‖w-z₂‖⁻¹)*(B+(1+K)/ρ+K*graphCutPoleWeight G z₁ z₂) := by
  by_cases hNe : dysonConjugateIf f₁ z₁ ≠ dysonConjugateIf f₂ z₂
  · rw [signed_original_graph_residue_point_eq_analytic_add_jump x G t a b cL w z₁ z₂
      (hρ.trans_le hz₁) (hρ.trans_le hz₂) hL₁ hL₂ e f₁ f₂ hNe,norm_mul]
    have hC : ‖(2*Real.pi*I:ℂ)‖=2*Real.pi := by
      simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg Real.pi_pos.le,Complex.norm_ofNat]
    rw [hC]
    have h := mul_le_mul_of_nonneg_left
      (norm_signed_graph_residue_sum_le_outer_bound x G hEven t a b hρ hw hz₁ hz₂ hW₁ hW₂
        hA hB hK e f₁ f₂) (by positivity : 0 ≤ 2*Real.pi)
    exact h.trans_eq (by ring)
  · have hEq := not_ne_iff.mp hNe
    simp only [dysonSignedOriginalGraphResiduePointKernel,dysonOriginalGraphResiduePointKernel,
      gaussianTwoPoleResidueDifference,hEq,sub_self,div_zero,mul_zero,norm_zero]
    have hAN := (norm_nonneg _).trans hA
    have hBN := (norm_nonneg _).trans hB
    have hKN := (norm_nonneg _).trans hK
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hAN) (by positivity))
      (by have hJ := graphCutPoleWeight_nonneg G z₁ z₂;positivity)

end
end AggarwalHuang
