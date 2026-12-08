import AggarwalHuang.DyadicShellLogIntegral

/-!
# The source-controlled logarithmic shell budget

A polynomial lower cutoff and linear outer radius give at most
`66 * log P` dyadic shell contributions. The integral conclusions use
the genuine shell integrals for the actual measure.
-/

namespace AggarwalHuang

open MeasureTheory

noncomputable section

theorem dyadicShellLogHorizon_le_core_log_budget {P δ K : ℝ}
    (hP : 2 ≤ P) (hδ : 0 < δ) (hδK : δ ≤ K)
    (hLower : (140000*P^10)⁻¹ ≤ δ) (hUpper : K ≤ 4*P) :
    (dyadicShellLogHorizon δ K:ℝ) ≤ 66*Real.log P := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hDen : 0 < 140000*P^10 := by positivity
  have hInv : δ⁻¹ ≤ 140000*P^10 := by
    simpa using (inv_le_inv₀ hδ (inv_pos.mpr hDen)).mpr hLower
  have hRatio : K/δ ≤ 560000*P^11 := by
    have h := mul_le_mul hUpper hInv (inv_nonneg.mpr hδ.le)
      (by positivity : (0:ℝ) ≤ 4*P)
    simpa only [div_eq_mul_inv] using h.trans_eq (by ring)
  have hLog2Half : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have hLog2 : 0 < Real.log 2 := by linarith only [hLog2Half]
  have hLogP : (1/2:ℝ) ≤ Real.log P :=
    hLog2Half.trans (Real.log_le_log (by norm_num) hP)
  have hConstant : Real.log 560000 ≤ 20*Real.log P := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<560000)
      (by norm_num : (560000:ℝ)≤2^20)
    rw [Real.log_pow] at h
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hP
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,h2]
  have hLogRatio : Real.log (K/δ) ≤ 31*Real.log P := by
    have h := Real.log_le_log (div_pos (hδ.trans_le hδK) hδ) hRatio
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,hConstant]
  have hQuotient : Real.log (K/δ)/Real.log 2 ≤ 62*Real.log P := by
    apply (div_le_iff₀ hLog2).mpr
    have hProduct := mul_le_mul_of_nonneg_left hLog2Half
      (by linarith only [hLogP] : 0 ≤ 62*Real.log P)
    nlinarith only [hLogRatio,hProduct]
  exact (dyadicShellLogHorizon_bounds hδ hδK).2.trans (by
    linarith only [hQuotient,hLogP])

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integrable_and_integral_le_core_log_of_dyadic_shell_bounds
    (μ : Measure Ω) (R : Ω → ℝ) (hR : Measurable R) {P δ K C : ℝ}
    (hP : 2 ≤ P) (hδ : 0 < δ) (hδK : δ ≤ K) (hC : 0 ≤ C)
    (hLower : (140000*P^10)⁻¹ ≤ δ) (hUpper : K ≤ 4*P) {f : Ω → ℝ}
    (hRadius : ∀ᵐ x ∂μ,δ ≤ R x ∧ R x ≤ K)
    (hI : ∀ i < dyadicShellLogHorizon δ K,IntegrableOn f (dyadicShell R δ i) μ)
    (hB : ∀ i < dyadicShellLogHorizon δ K,(∫ x in dyadicShell R δ i,f x ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x,f x ∂μ) ≤ 66*C*Real.log P := by
  obtain ⟨hUpperRadius,hCount⟩ := dyadicShellLogHorizon_bounds hδ hδK
  obtain ⟨hInt,hBound⟩ := integrableOn_dyadicAnnulus_and_integral_le_mul μ R hR hδ
    (dyadicShellLogHorizon δ K) hI hB
  have hAE : ∀ᵐ x ∂μ,x ∈ dyadicAnnulus R δ (dyadicShellLogHorizon δ K) :=
    hRadius.mono fun x hx => ⟨hx.1,hx.2.trans_lt hUpperRadius⟩
  have hMeasure : μ.restrict (dyadicAnnulus R δ (dyadicShellLogHorizon δ K))=μ :=
    Measure.restrict_eq_self_of_ae_mem hAE
  change Integrable f (μ.restrict _) at hInt
  change (∫ x,f x ∂μ.restrict _ ) ≤ _ at hBound
  rw [hMeasure] at hInt hBound
  refine ⟨hInt,hBound.trans ?_⟩
  have h := mul_le_mul_of_nonneg_right
    (dyadicShellLogHorizon_le_core_log_budget hP hδ hδK hLower hUpper) hC
  nlinarith only [h]

end
end AggarwalHuang
