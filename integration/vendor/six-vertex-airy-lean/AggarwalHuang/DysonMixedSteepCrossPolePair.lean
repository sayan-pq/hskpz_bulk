import AggarwalHuang.DysonMixedSteepPolePair
import AggarwalHuang.DysonInversePhaseCrossPair

/-!
# Actual steep inverse-gradient bounds for conjugate pole pairs
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

theorem dyson_mixed_steep_cross_pole_pair_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ q r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ) (hq : 0 < q) (hr : 0 < r) {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q:ℂ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r:ℂ))
 :
    ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) w)⁻¹‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖w-conj z‖^2 ≤
        16*(1+q⁻¹)*(1+r⁻¹) := by
  let F₁ := finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x
  let F₂ := finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x
  let R := dysonBandPhaseInverseRadius q
  let S := dysonBandPhaseInverseRadius r
  let K := ‖(deriv F₁ w)⁻¹‖*‖(deriv F₂ z)⁻¹‖/‖w-conj z‖^2
  have hR : 0 < R := dysonBandPhaseInverseRadius_pos hq
  have hS : 0 < S := dysonBandPhaseInverseRadius_pos hr
  change F₁ w=F₁ (stieltjesSpectralPoint u₁ v₁)-(q:ℂ) at hW
  change F₂ z=F₂ (stieltjesSpectralPoint u₂ v₂)+(r:ℂ) at hZ
  have hRSmall : R ≤ 1/4 := min_le_right _ _
  have hSSmall : S ≤ 1/4 := min_le_right _ _
  have hMargin₁ : R+|(F₁ w).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2 := by
    change F₁ w=F₁ (stieltjesSpectralPoint u₁ v₁)-(q:ℂ) at hW
    rw [hW]
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]
    linarith only [hRSmall,hBand₁]
  have hMargin₂ : S+|(F₂ z).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/2 := by
    change F₂ z=F₂ (stieltjesSpectralPoint u₂ v₂)+(r:ℂ) at hZ
    rw [hZ]
    simp only [Complex.add_im,Complex.ofReal_im,add_zero]
    linarith only [hSSmall,hBand₂]
  have hCritical₁ : R ≤ ‖F₁ w-F₁ (stieltjesSpectralPoint u₁ v₁)‖ := by
    rw [hW]
    rw [sub_sub_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
    exact (min_le_left _ _).trans (by linarith only [hq])
  have hCritical₂ : S ≤ ‖F₂ z-F₂ (stieltjesSpectralPoint u₂ v₂)‖ := by
    rw [hZ,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (min_le_left _ _).trans (by linarith only [hr])
  have hPair := dyson_mixed_inverse_phase_gradient_cross_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hw hz hR hS hMargin₁ hMargin₂ hCritical₁ hCritical₂
  have hScaled : R*S*K ≤ 1 := by convert hPair using 1;ring
  have hK : K=(R*S*K)*(R⁻¹*S⁻¹) := by field_simp [hR.ne',hS.ne']
  have hInv := mul_le_mul (inv_dysonBandPhaseInverseRadius_le hq) (inv_dysonBandPhaseInverseRadius_le hr)
    (inv_nonneg.mpr hS.le) (by positivity : 0 ≤ 4*(1+q⁻¹))
  calc
    K ≤ R⁻¹*S⁻¹ := by
      rw [hK]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hScaled
        (mul_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hS.le))
    _ ≤ (4*(1+q⁻¹))*(4*(1+r⁻¹)) := hInv
    _ = _ := by ring

end
end AggarwalHuang
