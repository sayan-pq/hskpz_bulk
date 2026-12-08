import AggarwalHuang.DysonGraphResidueAnalyticPointKernel
import AggarwalHuang.ConjugatedFourPoleDomination
import AggarwalHuang.DysonGraphCutLogDerivative
import AggarwalHuang.DysonDescentPhaseCycleProduct

/-! # Conjugation and vertical separation for the analytic graph–residue factor -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem gaussianAnalyticDividedDifference_dyson_conj {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (w z : ℂ) :
    gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t E (conj w) (conj z)=
      conj (gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t E w z) := by
  by_cases h : w=z
  · subst w
    simp only [gaussianAnalyticDividedDifference,dslope_same,deriv_gaussianInverseHeatIntegrand_dyson_conj_all]
  · have hConj : conj w ≠ conj z := by
      intro hEq
      apply h
      simpa only [conj_conj] using congrArg conj hEq
    rw [gaussianAnalyticDividedDifference_of_ne _ _ _ hConj,
      gaussianAnalyticDividedDifference_of_ne _ _ _ h,
      gaussianInverseHeatIntegrand_dyson_conj,gaussianInverseHeatIntegrand_dyson_conj,map_div₀,map_sub]
    rw [map_sub]

theorem norm_gaussian_ratio_dysonConjugateIf {n : ℕ} (x : Fin n → ℝ)
    (t E : ℝ) (w z : ℂ) (e f : Bool) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e w)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f z)‖=
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z‖ := by
  cases e <;> cases f
  all_goals simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,norm_div,
    gaussianInverseHeatIntegrand_dyson_conj,norm_conj]

theorem norm_gaussian_dd_ratio_same_dysonConjugateIf {n : ℕ} (x : Fin n → ℝ)
    (t E : ℝ) (w z : ℂ) (f : Bool) :
    ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t E
      (dysonConjugateIf f w) (dysonConjugateIf f z)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf f w)‖=
    ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t E w z/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w‖ := by
  cases f
  · rfl
  · simp only [dysonConjugateIf,if_true,gaussianAnalyticDividedDifference_dyson_conj,
      gaussianInverseHeatIntegrand_dyson_conj,norm_div,norm_conj]

theorem height_le_norm_sub_different_dysonConjugateIf {ρ : ℝ} {w z : ℂ}
    (hρ : 0 ≤ ρ) (hw : ρ ≤ w.im) (hz : ρ ≤ z.im) {e f : Bool} (hEF : e ≠ f) :
    ρ ≤ ‖dysonConjugateIf e w-dysonConjugateIf f z‖ := by
  cases e <;> cases f
  · exact (hEF rfl).elim
  · change ρ ≤ ‖w-conj z‖
    have h := Complex.abs_im_le_norm (w-conj z)
    simp only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add] at h
    have hAbs := le_abs_self (w.im+z.im)
    linarith only [h,hAbs,hw,hz,hρ]
  · change ρ ≤ ‖conj w-z‖
    have h := Complex.abs_im_le_norm (conj w-z)
    simp only [Complex.sub_im,Complex.conj_im,show -w.im-z.im= -(w.im+z.im) by ring,abs_neg] at h
    have hAbs := le_abs_self (w.im+z.im)
    linarith only [h,hAbs,hw,hz,hρ]
  · exact (hEF rfl).elim

theorem inv_norm_sub_dysonConjugateIf_le {w z : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im)
    (hNe : w ≠ z) (e f : Bool) :
    ‖dysonConjugateIf e w-dysonConjugateIf f z‖⁻¹ ≤ ‖w-z‖⁻¹ :=
  inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hNe))
    (norm_sub_le_norm_conjugateIf_sub hw hz e f)

theorem norm_gaussian_dd_div_le_of_ratio {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    {w z : ℂ} (hNe : w ≠ z)
    (hF : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w ≠ 0) {K : ℝ}
    (hRatio : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w‖ ≤ K) :
    ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t E w z/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w‖ ≤ (1+K)/‖w-z‖ := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  change ‖F z/F w‖ ≤ K at hRatio
  change ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t E w z/F w‖ ≤ (1+K)/‖w-z‖
  have hEq : gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t E w z/F w=
      (1-F z/F w)/(w-z) := by
    rw [gaussianAnalyticDividedDifference_of_ne _ _ _ hNe]
    dsimp only [F]
    field_simp [hF,sub_ne_zero.mpr hNe]
  rw [hEq,norm_div]
  have h : ‖1-F z/F w‖ ≤ 1+K := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖F z/F w‖ := norm_sub_le _ _
      _ ≤ 1+K := by rw [norm_one];exact add_le_add_right hRatio 1
  exact div_le_div_of_nonneg_right h (norm_nonneg _)

def dysonSignedGraphResidueAnalyticPointKernel {n : ℕ} (x : Fin n → ℝ) (G : VerticalGraph)
    (t a b : ℝ) (w z₁ z₂ : ℂ) (e f₁ f₂ : Bool) : ℂ :=
  dysonGraphResidueAnalyticPointKernel x G t a b
    (dysonConjugateIf e w) (dysonConjugateIf f₁ z₁) (dysonConjugateIf f₂ z₂)

private theorem measurable_signed_triple_composition (K : ℂ × (ℂ × ℂ) → ℂ)
    (hK : Measurable K) (e f₁ f₂ : Bool) :
    Measurable (fun p : ℂ × (ℂ × ℂ) => K
      (dysonConjugateIf e p.1,(dysonConjugateIf f₁ p.2.1,dysonConjugateIf f₂ p.2.2))) :=
  hK.comp (((continuous_dysonConjugateIf e).measurable.comp measurable_fst).prodMk
    (((continuous_dysonConjugateIf f₁).measurable.comp measurable_snd.fst).prodMk
      ((continuous_dysonConjugateIf f₂).measurable.comp measurable_snd.snd)))

theorem measurable_dysonSignedGraphResidueAnalyticPointKernel {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a b : ℝ) (e f₁ f₂ : Bool) :
    Measurable (fun p : ℂ × (ℂ × ℂ) => dysonSignedGraphResidueAnalyticPointKernel x G t a b
      p.1 p.2.1 p.2.2 e f₁ f₂) :=
  measurable_signed_triple_composition
    (fun p : ℂ × (ℂ × ℂ) => dysonGraphResidueAnalyticPointKernel x G t a b p.1 p.2.1 p.2.2)
    (measurable_dysonGraphResidueAnalyticPointKernel x G t a b) e f₁ f₂

theorem norm_signed_graph_residue_analytic_point_le {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a b : ℝ) {ρ A B K : ℝ} (hρ : 0 < ρ) {w z₁ z₂ : ℂ}
    (hw : ρ ≤ w.im) (hz₁ : ρ ≤ z₁.im) (hz₂ : ρ ≤ z₂.im)
    (hW₁ : w ≠ z₁) (hW₂ : w ≠ z₂)
    (hA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hB : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b z₁ z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ B)
    (hK : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ K)
    (e f₁ f₂ : Bool) :
    ‖dysonSignedGraphResidueAnalyticPointKernel x G t a b w z₁ z₂ e f₁ f₂‖ ≤
      A*B*(‖w-z₁‖⁻¹*‖w-z₂‖⁻¹)+A*(1+K)/ρ^2*(‖w-z₁‖⁻¹+‖w-z₂‖⁻¹) := by
  have hAN : 0 ≤ A := (norm_nonneg _).trans hA
  have hBN : 0 ≤ B := (norm_nonneg _).trans hB
  have hKN : 0 ≤ K := (norm_nonneg _).trans hK
  have hw0 : 0 ≤ w.im := hρ.le.trans hw
  have hz₁0 : 0 ≤ z₁.im := hρ.le.trans hz₁
  have hz₂0 : 0 ≤ z₂.im := hρ.le.trans hz₂
  have hGauge : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf e w)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf f₂ z₂)‖ ≤ A := by
    rw [norm_gaussian_ratio_dysonConjugateIf]
    exact hA
  by_cases hSame : f₁=f₂
  · subst f₂
    have hDD : ‖gaussianAnalyticDividedDifference (dysonStartingPolynomial x) t b
        (dysonConjugateIf f₁ z₁) (dysonConjugateIf f₁ z₂)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₁ z₁)‖ ≤ B := by
      rw [norm_gaussian_dd_ratio_same_dysonConjugateIf]
      exact hB
    have hPoint := norm_dysonGraphResidueAnalyticPointKernel_le x G t a b _ _ _ hGauge hDD
    have hP := mul_le_mul (inv_norm_sub_dysonConjugateIf_le hw0 hz₁0 hW₁ e f₁)
      (inv_norm_sub_dysonConjugateIf_le hw0 hz₂0 hW₂ e f₁) (by positivity) (by positivity)
    have hFirst := hPoint.trans (mul_le_mul_of_nonneg_left hP (mul_nonneg hAN hBN))
    exact hFirst.trans (le_add_of_nonneg_right (by positivity))
  · have hD := height_le_norm_sub_different_dysonConjugateIf hρ.le hz₁ hz₂ hSame
    have hNe : dysonConjugateIf f₁ z₁ ≠ dysonConjugateIf f₂ z₂ := by
      apply sub_ne_zero.mp
      exact norm_ne_zero_iff.mp (ne_of_gt (hρ.trans_le hD))
    have hF : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₁ z₁) ≠ 0 :=
      gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b _
        (fun i => dysonConjugateIf_ne_real_of_upper (hρ.trans_le hz₁) f₁ (x i))
    have hRatio : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₂ z₂)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₁ z₁)‖ ≤ K := by
      rw [norm_gaussian_ratio_dysonConjugateIf]
      exact hK
    have hDD := (norm_gaussian_dd_div_le_of_ratio x t b hNe hF hRatio).trans
      (div_le_div_of_nonneg_left (by linarith only [hKN] : 0 ≤ 1+K) hρ hD)
    have hPoint := norm_dysonGraphResidueAnalyticPointKernel_le x G t a b _ _ _ hGauge hDD
    have hCases : e=f₁ ∨ e=f₂ := by cases e <;> cases f₁ <;> cases f₂ <;> simp_all
    have hProduct :
        ‖dysonConjugateIf e w-dysonConjugateIf f₁ z₁‖⁻¹*
          ‖dysonConjugateIf e w-dysonConjugateIf f₂ z₂‖⁻¹ ≤
          ρ⁻¹*(‖w-z₁‖⁻¹+‖w-z₂‖⁻¹) := by
      rcases hCases with hMatch|hMatch
      · subst e
        have hOpp := inv_anti₀ hρ (height_le_norm_sub_different_dysonConjugateIf hρ.le hw hz₂ hSame)
        have hEq : ‖dysonConjugateIf f₁ w-dysonConjugateIf f₁ z₁‖=‖w-z₁‖ := by
          cases f₁
          · rfl
          · simp only [dysonConjugateIf,if_true,←map_sub,norm_conj]
        rw [hEq]
        have h := mul_le_mul_of_nonneg_left hOpp (by positivity : 0 ≤ ‖w-z₁‖⁻¹)
        nlinarith only [h,mul_nonneg (inv_nonneg.mpr hρ.le) (by positivity : 0 ≤ ‖w-z₂‖⁻¹)]
      · subst e
        have hOpp := inv_anti₀ hρ (height_le_norm_sub_different_dysonConjugateIf hρ.le hw hz₁ (Ne.symm hSame))
        have hEq : ‖dysonConjugateIf f₂ w-dysonConjugateIf f₂ z₂‖=‖w-z₂‖ := by
          cases f₂
          · rfl
          · simp only [dysonConjugateIf,if_true,←map_sub,norm_conj]
        rw [hEq]
        have h := mul_le_mul_of_nonneg_right hOpp (by positivity : 0 ≤ ‖w-z₂‖⁻¹)
        nlinarith only [h,mul_nonneg (inv_nonneg.mpr hρ.le) (by positivity : 0 ≤ ‖w-z₁‖⁻¹)]
    have hSecond := hPoint.trans (mul_le_mul_of_nonneg_left hProduct (by positivity : 0 ≤ A*((1+K)/ρ)))
    have hEq : A*((1+K)/ρ)*(ρ⁻¹*(‖w-z₁‖⁻¹+‖w-z₂‖⁻¹))=
        A*(1+K)/ρ^2*(‖w-z₁‖⁻¹+‖w-z₂‖⁻¹) := by field_simp
    exact hSecond.trans (hEq.le.trans (le_add_of_nonneg_left (by positivity)))

end
end AggarwalHuang
