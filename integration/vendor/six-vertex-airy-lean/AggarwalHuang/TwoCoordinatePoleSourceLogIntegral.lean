import AggarwalHuang.TwoCoordinatePoleShellIntegral

/-! # Polynomial source cutoffs give a logarithmic two-coordinate pole bound -/

namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem twoCoordinatePole_log_budget {P δ R : ℝ}
    (hP : 2 ≤ P) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hLower : (140000*P^10)⁻¹ ≤ δ) (hUpper : R ≤ P^2) :
    2+Real.log (R/δ)/Real.log 2 ≤ 66*Real.log P := by
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hDen : 0 < 140000*P^10 := by positivity
  have hInv : δ⁻¹ ≤ 140000*P^10 := by
    simpa using (inv_le_inv₀ hδ (inv_pos.mpr hDen)).mpr hLower
  have hRatio : R/δ ≤ 140000*P^12 := by
    have h := mul_le_mul hUpper hInv (inv_nonneg.mpr hδ.le) (sq_nonneg P)
    simpa only [div_eq_mul_inv] using h.trans_eq (by ring)
  have hLog2Half : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have hLog2 : 0 < Real.log 2 := by linarith only [hLog2Half]
  have hLogP : (1/2:ℝ) ≤ Real.log P :=
    hLog2Half.trans (Real.log_le_log (by norm_num) hP)
  have hConstant : Real.log 140000 ≤ 18*Real.log P := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<140000)
      (by norm_num : (140000:ℝ)≤2^18)
    rw [Real.log_pow] at h
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hP
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,h2]
  have hLogRatio : Real.log (R/δ) ≤ 30*Real.log P := by
    have h := Real.log_le_log (div_pos (hδ.trans_le hδR) hδ) hRatio
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,hConstant]
  have hQuotient : Real.log (R/δ)/Real.log 2 ≤ 60*Real.log P := by
    apply (div_le_iff₀ hLog2).mpr
    have hProduct := mul_le_mul_of_nonneg_left hLog2Half
      (by linarith only [hLogP] : 0 ≤ 60*Real.log P)
    nlinarith only [hLogRatio,hProduct]
  linarith only [hQuotient,hLogP]

theorem twoCoordinatePole_integrable_integral_norm_le_source_log
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {S : Set (ℝ×ℝ)} (hS : MeasurableSet S) (D : ℝ×ℝ → ℝ) (hD : Measurable D)
    {A C δ R P : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hP : 2 ≤ P) (hLower : (140000*P^10)⁻¹ ≤ δ) (hUpper : R ≤ P^2)
    {F : ℝ×ℝ → 𝔼}
    (hM : AEStronglyMeasurable F (((volume : Measure ℝ).prod volume).restrict S))
    (hRadius : ∀ p ∈ S, δ ≤ D p ∧ D p ≤ R)
    (hCoord : ∀ p ∈ S, |p.1| ≤ C*D p ∧ |p.2| ≤ C*D p)
    (hDom : ∀ p ∈ S, ‖F p‖ ≤ A/(D p)^2) :
    IntegrableOn F S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S, ‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        1056*A*C^2*Real.log P := by
  obtain ⟨hI,hB⟩ := twoCoordinatePole_integrable_integral_norm_le_log hS D hD hA hC hδ hδR
    hM hRadius hCoord hDom
  refine ⟨hI,hB.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (twoCoordinatePole_log_budget hP hδ hδR hLower hUpper)
    (by positivity : 0 ≤ 16*A*C^2)
  nlinarith only [h]

end
end AggarwalHuang
