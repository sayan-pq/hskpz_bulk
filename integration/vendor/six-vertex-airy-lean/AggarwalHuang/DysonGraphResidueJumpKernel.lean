import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel

/-! # Measurability and reflected pole domination of the genuine graph–residue jump -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem measurable_dysonGraphResidueJumpPointKernel {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a b : ℝ) :
    Measurable (fun p : ℂ × (ℂ × ℂ) => dysonGraphResidueJumpPointKernel x G t a b p.1 p.2.1 p.2.2) := by
  have hA := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have hB := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hCut := measurable_verticalGraphCutValue G
  unfold dysonGraphResidueJumpPointKernel
  exact ((((hA.comp measurable_fst).div (hA.comp measurable_snd.snd)).mul
    ((hB.comp measurable_snd.snd).div (hB.comp measurable_snd.fst))).mul
      ((hCut.comp measurable_snd.fst).sub (hCut.comp measurable_snd.snd))).div
        (((measurable_fst.sub measurable_snd.fst).mul (measurable_fst.sub measurable_snd.snd)).mul
          (measurable_snd.fst.sub measurable_snd.snd))

theorem norm_dysonGraphResidueJumpPointKernel_le {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a b : ℝ) (w z₁ z₂ : ℂ) {A B : ℝ}
    (hA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hB : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ B) :
    ‖dysonGraphResidueJumpPointKernel x G t a b w z₁ z₂‖ ≤
      A*B*(‖w-z₁‖⁻¹*‖w-z₂‖⁻¹*‖z₁-z₂‖⁻¹) := by
  have hAN : 0 ≤ A := (norm_nonneg _).trans hA
  have hBN : 0 ≤ B := (norm_nonneg _).trans hB
  unfold dysonGraphResidueJumpPointKernel
  rw [norm_div,norm_mul,norm_mul,norm_mul,norm_mul]
  have h := mul_le_mul (mul_le_mul hA hB (norm_nonneg _) hAN)
    (norm_verticalGraphCutValue_sub_le_one G z₁ z₂) (norm_nonneg _) (mul_nonneg hAN hBN)
  have h' := div_le_div_of_nonneg_right h
    (mul_nonneg (mul_nonneg (norm_nonneg (w-z₁)) (norm_nonneg (w-z₂))) (norm_nonneg (z₁-z₂)))
  exact h'.trans_eq (by simp only [div_eq_mul_inv,mul_inv,mul_one])

def dysonSignedGraphResidueJumpPointKernel {n : ℕ} (x : Fin n → ℝ) (G : VerticalGraph)
    (t a b : ℝ) (w z₁ z₂ : ℂ) (e f₁ f₂ : Bool) : ℂ :=
  dysonGraphResidueJumpPointKernel x G t a b
    (dysonConjugateIf e w) (dysonConjugateIf f₁ z₁) (dysonConjugateIf f₂ z₂)

private theorem measurable_jump_signed_composition (K : ℂ × (ℂ × ℂ) → ℂ)
    (hK : Measurable K) (e f₁ f₂ : Bool) :
    Measurable (fun p : ℂ × (ℂ × ℂ) => K
      (dysonConjugateIf e p.1,(dysonConjugateIf f₁ p.2.1,dysonConjugateIf f₂ p.2.2))) :=
  hK.comp (((continuous_dysonConjugateIf e).measurable.comp measurable_fst).prodMk
    (((continuous_dysonConjugateIf f₁).measurable.comp measurable_snd.fst).prodMk
      ((continuous_dysonConjugateIf f₂).measurable.comp measurable_snd.snd)))

theorem measurable_dysonSignedGraphResidueJumpPointKernel {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a b : ℝ) (e f₁ f₂ : Bool) :
    Measurable (fun p : ℂ × (ℂ × ℂ) => dysonSignedGraphResidueJumpPointKernel x G t a b
      p.1 p.2.1 p.2.2 e f₁ f₂) :=
  measurable_jump_signed_composition
    (fun p : ℂ × (ℂ × ℂ) => dysonGraphResidueJumpPointKernel x G t a b p.1 p.2.1 p.2.2)
    (measurable_dysonGraphResidueJumpPointKernel x G t a b) e f₁ f₂

theorem norm_signed_graph_residue_jump_point_le {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t a b : ℝ) {A B : ℝ} {w z₁ z₂ : ℂ}
    (hw : 0 ≤ w.im) (hz₁ : 0 ≤ z₁.im) (hz₂ : 0 ≤ z₂.im)
    (hW₁ : w ≠ z₁) (hW₂ : w ≠ z₂) (h₁₂ : z₁ ≠ z₂)
    (hA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ A)
    (hB : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ B)
    (e f₁ f₂ : Bool) :
    ‖dysonSignedGraphResidueJumpPointKernel x G t a b w z₁ z₂ e f₁ f₂‖ ≤
      A*B*(‖w-z₁‖⁻¹*‖w-z₂‖⁻¹*‖z₁-z₂‖⁻¹) := by
  have hGaugeA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf e w)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf f₂ z₂)‖ ≤ A := by
    rw [norm_gaussian_ratio_dysonConjugateIf]
    exact hA
  have hGaugeB : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₂ z₂)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₁ z₁)‖ ≤ B := by
    rw [norm_gaussian_ratio_dysonConjugateIf]
    exact hB
  have hPoint := norm_dysonGraphResidueJumpPointKernel_le x G t a b _ _ _ hGaugeA hGaugeB
  have hPair := mul_le_mul
    (mul_le_mul (inv_norm_sub_dysonConjugateIf_le hw hz₁ hW₁ e f₁)
      (inv_norm_sub_dysonConjugateIf_le hw hz₂ hW₂ e f₂) (by positivity) (by positivity))
    (inv_norm_sub_dysonConjugateIf_le hz₁ hz₂ h₁₂ f₁ f₂) (by positivity) (by positivity)
  exact hPoint.trans (mul_le_mul_of_nonneg_left hPair
    (mul_nonneg ((norm_nonneg _).trans hA) ((norm_nonneg _).trans hB)))

theorem verticalGraphCutValue_dysonConjugateIf (G : VerticalGraph)
    (hEven : ∀ y,(G.path (-y)).re=(G.path y).re) (f : Bool) (z : ℂ) :
    verticalGraphCutValue G (dysonConjugateIf f z)=verticalGraphCutValue G z := by
  cases f
  · rfl
  · simp only [dysonConjugateIf,if_true,verticalGraphCutValue,Complex.conj_im,Complex.conj_re,hEven]

theorem dysonSignedGraphResidueJumpPointKernel_eq_zero_of_cut_eq {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (hEven : ∀ y,(G.path (-y)).re=(G.path y).re)
    (t a b : ℝ) (w z₁ z₂ : ℂ) (e f₁ f₂ : Bool)
    (hCut : verticalGraphCutValue G z₁=verticalGraphCutValue G z₂) :
    dysonSignedGraphResidueJumpPointKernel x G t a b w z₁ z₂ e f₁ f₂=0 := by
  unfold dysonSignedGraphResidueJumpPointKernel dysonGraphResidueJumpPointKernel
  rw [verticalGraphCutValue_dysonConjugateIf G hEven,verticalGraphCutValue_dysonConjugateIf G hEven,hCut,sub_self,mul_zero,zero_div]

end
end AggarwalHuang
