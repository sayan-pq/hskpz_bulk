import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A one-thirtieth core cancels the inverse-radius three-pole factor -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem tinyCore_pair_majorant_integrable_integral_norm_le {r : ℝ} (hr : 0 < r)
    {ν : Measure (ℝ × ℝ)} [SFinite ν] {G : ℝ × ℝ → ℂ}
    (hG : Integrable G ν) {F : ℝ × (ℝ × ℝ) → ℂ}
    (hF : AEStronglyMeasurable F (((volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))).prod ν))
    (hDom : ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))).prod ν),
      ‖F p‖ ≤ (12/r)*‖G p.2‖) :
    Integrable F (((volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))).prod ν) ∧
      (∫ p,‖F p‖ ∂(((volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))).prod ν)) ≤
        ∫ p,‖G p‖ ∂ν := by
  let μ := (volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))
  let M := fun p : ℝ × (ℝ × ℝ) => (12/r)*‖G p.2‖
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have hMI : Integrable M (μ.prod ν) := by
    simpa only [M,one_mul] using (hOne.mul_prod hG.norm).const_mul (12/r)
  have hFI : Integrable F (μ.prod ν) := hMI.mono' hF hDom
  have hMass : (∫ _ : ℝ,(1:ℝ) ∂μ)=r/15 := by
    rw [integral_const]
    simp only [μ,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
      Real.volume_real_Icc_of_le (by linarith only [hr] : -(r/30) ≤ r/30)]
    ring
  have hEq : (∫ p,M p ∂μ.prod ν)=(4/5:ℝ)*(∫ p,‖G p‖ ∂ν) := by
    have h := integral_prod_mul (μ := μ) (ν := ν) (fun _ : ℝ => (1:ℝ)) (fun p => ‖G p‖)
    simp only [one_mul,hMass] at h
    dsimp only [M]
    rw [integral_const_mul,h]
    field_simp
    ring
  have hBound := integral_mono_ae hFI.norm hMI hDom
  rw [hEq] at hBound
  refine ⟨hFI,hBound.trans ?_⟩
  have hNonneg : 0 ≤ ∫ p,‖G p‖ ∂ν := integral_nonneg (fun p => norm_nonneg (G p))
  nlinarith only [hNonneg]

end
end AggarwalHuang
