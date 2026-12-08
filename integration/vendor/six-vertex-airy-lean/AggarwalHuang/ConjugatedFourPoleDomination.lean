import AggarwalHuang.DysonSignedSteepPhaseCycle

/-! # Reflection can only enlarge distances between upper-half-plane points -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem norm_sub_le_norm_conjugateIf_sub {w z : ℂ} (hw : 0 ≤ w.im) (hz : 0 ≤ z.im)
    (e f : Bool) : ‖w-z‖ ≤ ‖dysonConjugateIf e w-dysonConjugateIf f z‖ := by
  cases e <;> cases f
  all_goals
    simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true]
    simp only [Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
    nlinarith only [mul_nonneg hw hz]

def conjugatedFourPoleCycle (a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ : ℂ)
    (e₁ e₂ f₁ f₂ : Bool) : ℂ :=
  (dysonConjugateIf e₁ a₁*dysonConjugateIf e₂ a₂*
    dysonConjugateIf f₁ b₁*dysonConjugateIf f₂ b₂)/
  ((dysonConjugateIf e₁ w₁-dysonConjugateIf f₁ z₁)*
    (dysonConjugateIf e₁ w₁-dysonConjugateIf f₂ z₂)*
    (dysonConjugateIf e₂ w₂-dysonConjugateIf f₁ z₁)*
    (dysonConjugateIf e₂ w₂-dysonConjugateIf f₂ z₂))

theorem norm_conjugatedFourPoleCycle_le (a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ : ℂ)
    (hw₁ : 0 ≤ w₁.im) (hw₂ : 0 ≤ w₂.im) (hz₁ : 0 ≤ z₁.im) (hz₂ : 0 ≤ z₂.im)
    (h11 : w₁ ≠ z₁) (h12 : w₁ ≠ z₂) (h21 : w₂ ≠ z₁) (h22 : w₂ ≠ z₂)
    (e₁ e₂ f₁ f₂ : Bool) :
    ‖conjugatedFourPoleCycle a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ e₁ e₂ f₁ f₂‖ ≤
      ‖a₁*a₂*b₁*b₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ := by
  have hD : ‖w₁-z₁‖*‖w₁-z₂‖*‖w₂-z₁‖*‖w₂-z₂‖ ≤
      ‖dysonConjugateIf e₁ w₁-dysonConjugateIf f₁ z₁‖*
      ‖dysonConjugateIf e₁ w₁-dysonConjugateIf f₂ z₂‖*
      ‖dysonConjugateIf e₂ w₂-dysonConjugateIf f₁ z₁‖*
      ‖dysonConjugateIf e₂ w₂-dysonConjugateIf f₂ z₂‖ := by
    gcongr
    · exact norm_sub_le_norm_conjugateIf_sub hw₁ hz₁ e₁ f₁
    · exact norm_sub_le_norm_conjugateIf_sub hw₁ hz₂ e₁ f₂
    · exact norm_sub_le_norm_conjugateIf_sub hw₂ hz₁ e₂ f₁
    · exact norm_sub_le_norm_conjugateIf_sub hw₂ hz₂ e₂ f₂
  have hPos : 0 < ‖w₁-z₁‖*‖w₁-z₂‖*‖w₂-z₁‖*‖w₂-z₂‖ := by
    exact mul_pos (mul_pos (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h11))
      (norm_pos_iff.mpr (sub_ne_zero.mpr h12))) (norm_pos_iff.mpr (sub_ne_zero.mpr h21)))
      (norm_pos_iff.mpr (sub_ne_zero.mpr h22))
  simp only [conjugatedFourPoleCycle,norm_div,norm_mul,norm_dysonConjugateIf]
  exact div_le_div_of_nonneg_left (by positivity) hPos hD

theorem aemeasurable_conjugatedFourPoleCycle {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {A₁ A₂ B₁ B₂ W₁ W₂ Z₁ Z₂ : Ω → ℂ}
    (hA₁ : AEMeasurable A₁ μ) (hA₂ : AEMeasurable A₂ μ)
    (hB₁ : AEMeasurable B₁ μ) (hB₂ : AEMeasurable B₂ μ)
    (hW₁ : AEMeasurable W₁ μ) (hW₂ : AEMeasurable W₂ μ)
    (hZ₁ : AEMeasurable Z₁ μ) (hZ₂ : AEMeasurable Z₂ μ)
    (e₁ e₂ f₁ f₂ : Bool) :
    AEMeasurable (fun p => conjugatedFourPoleCycle
      (A₁ p) (A₂ p) (B₁ p) (B₂ p) (W₁ p) (W₂ p) (Z₁ p) (Z₂ p) e₁ e₂ f₁ f₂) μ := by
  have hE₁ := (continuous_dysonConjugateIf e₁).measurable
  have hE₂ := (continuous_dysonConjugateIf e₂).measurable
  have hF₁ := (continuous_dysonConjugateIf f₁).measurable
  have hF₂ := (continuous_dysonConjugateIf f₂).measurable
  exact ((((hE₁.comp_aemeasurable hA₁).mul (hE₂.comp_aemeasurable hA₂)).mul
    (hF₁.comp_aemeasurable hB₁)).mul (hF₂.comp_aemeasurable hB₂)).div
    (((((hE₁.comp_aemeasurable hW₁).sub (hF₁.comp_aemeasurable hZ₁)).mul
      ((hE₁.comp_aemeasurable hW₁).sub (hF₂.comp_aemeasurable hZ₂))).mul
      ((hE₂.comp_aemeasurable hW₂).sub (hF₁.comp_aemeasurable hZ₁))).mul
      ((hE₂.comp_aemeasurable hW₂).sub (hF₂.comp_aemeasurable hZ₂)))

theorem norm_conjugated_finiteDysonPhase_weight_eq {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) {w₁ w₂ z₁ z₂ : ℂ}
    (hw₁ : 0 < w₁.im) (hw₂ : 0 < w₂.im) (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    (e₁ e₂ f₁ f₂ : Bool) :
    ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e₁ w₁)-
      finiteDysonPhase t b x (dysonConjugateIf f₁ z₁)+
      finiteDysonPhase t b x (dysonConjugateIf e₂ w₂)-
      finiteDysonPhase t a x (dysonConjugateIf f₂ z₂))‖=
    ‖Complex.exp (finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁+
      finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂)‖ := by
  simp only [Complex.norm_exp,Complex.sub_re,Complex.add_re]
  rw [re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hw₁ e₁,
    re_finiteDysonPhase_dysonConjugateIf_of_upper x t b hw₂ e₂,
    re_finiteDysonPhase_dysonConjugateIf_of_upper x t b hz₁ f₁,
    re_finiteDysonPhase_dysonConjugateIf_of_upper x t a hz₂ f₂]

end
end AggarwalHuang
