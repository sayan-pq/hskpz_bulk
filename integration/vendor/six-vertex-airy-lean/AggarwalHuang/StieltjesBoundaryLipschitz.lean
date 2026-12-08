import AggarwalHuang.StieltjesBoundaryCoordinates

/-!
# The global two-Lipschitz bound for the real characteristic coordinate
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped NNReal

noncomputable section

private theorem real_le_two_re_of_residual_norm_le {z : ℂ} {a : ℝ}
    (ha : 0 < a) (hNorm : ‖z-(a:ℂ)‖ ≤ ‖z‖) : a ≤ 2*z.re := by
  have hSq := mul_self_le_mul_self (norm_nonneg _) hNorm
  simp only [← pow_two,Complex.sq_norm] at hSq
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,sub_zero] at hSq
  by_contra! h
  have hPos := mul_pos ha (sub_pos.mpr h)
  nlinarith only [hSq,hPos]

/-- A positive real characteristic increment is at most twice its
corresponding real subordination increment. -/
theorem stieltjesBoundaryCoordinate_sub_le_two_mul
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {E F : ℝ} (hEF : E < F) :
    stieltjesBoundaryCoordinate μ τ F-stieltjesBoundaryCoordinate μ τ E ≤ 2*(F-E) := by
  let wE := stieltjesBoundaryPoint μ τ E
  let wF := stieltjesBoundaryPoint μ τ F
  let Y := stieltjesBoundaryCoordinate μ τ
  have hChar (r : ℝ) : stieltjesCharacteristic μ τ (stieltjesBoundaryPoint μ τ r)=(Y r:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using stieltjesCharacteristic_boundaryPoint_im μ hμ hτ r
  have hResidual : (wF-wE)-((Y F-Y E:ℝ):ℂ)=
      (τ:ℂ)*(stieltjesTransform μ wF-stieltjesTransform μ wE) := by
    have hE := hChar E
    have hF := hChar F
    dsimp only [stieltjesCharacteristic] at hE hF
    dsimp only [wE,wF]
    push_cast
    linear_combination hF-hE
  obtain ⟨hE,hEI,hEJ⟩ := admissible_stieltjesBoundaryPoint μ hμ hτ E
  obtain ⟨hF,hFI,hFJ⟩ := admissible_stieltjesBoundaryPoint μ hμ hτ F
  have hTransform := norm_stieltjesTransform_sub_le_of_square_bounds μ hE hF hEI hFI hEJ hFJ
  have hNorm : ‖(wF-wE)-((Y F-Y E:ℝ):ℂ)‖ ≤ ‖wF-wE‖ := by
    rw [hResidual,norm_mul,Complex.norm_real,Real.norm_of_nonneg hτ.le]
    exact (mul_le_mul_of_nonneg_left hTransform hτ.le).trans_eq
      (by rw [← mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul])
  have hY : 0 < Y F-Y E := sub_pos.mpr (strictMono_stieltjesBoundaryCoordinate μ hμ hτ hEF)
  have h := real_le_two_re_of_residual_norm_le hY hNorm
  simpa only [Complex.sub_re,wE,wF,stieltjesBoundaryPoint,stieltjesSpectralPoint_re] using h

/-- The real characteristic boundary coordinate is globally two-Lipschitz,
including the boundaries of spectral bands and gaps. -/
theorem lipschitz_stieltjesBoundaryCoordinate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    LipschitzWith (2:ℝ≥0) (stieltjesBoundaryCoordinate μ τ) := by
  apply LipschitzWith.of_dist_le_mul
  intro E F
  have hMono := (strictMono_stieltjesBoundaryCoordinate μ hμ hτ).monotone
  rcases lt_trichotomy E F with h | rfl | h
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hMono h.le)),
      abs_of_nonpos (sub_nonpos.mpr h.le),neg_sub,neg_sub]
    exact stieltjesBoundaryCoordinate_sub_le_two_mul μ hμ hτ h
  · simp
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hMono h.le)),
      abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact stieltjesBoundaryCoordinate_sub_le_two_mul μ hμ hτ h

end
end AggarwalHuang
