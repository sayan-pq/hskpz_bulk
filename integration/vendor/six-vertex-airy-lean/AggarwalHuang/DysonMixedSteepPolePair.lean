import AggarwalHuang.DysonMixedInversePhasePair

/-!
# Pole-pair bounds for two actual steep observation phases

A quarter-band leaves a uniform inverse-chart margin. The remaining
cross-observation phase gaps are explicit geometric inequalities.
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

def dysonBandPhaseInverseRadius (q : ℝ) : ℝ := min (q/2) (1/4)

theorem dysonBandPhaseInverseRadius_pos {q : ℝ} (hq : 0 < q) :
    0 < dysonBandPhaseInverseRadius q := by
  unfold dysonBandPhaseInverseRadius
  exact lt_min (by positivity) (by norm_num)

theorem inv_dysonBandPhaseInverseRadius_le {q : ℝ} (hq : 0 < q) :
    (dysonBandPhaseInverseRadius q)⁻¹ ≤ 4*(1+q⁻¹) := by
  by_cases hq1 : q ≤ 1/2
  · rw [dysonBandPhaseInverseRadius,min_eq_left (by linarith only [hq1]),inv_div,div_eq_mul_inv]
    have hInv : 0 ≤ q⁻¹ := inv_nonneg.mpr hq.le
    linarith only [hInv]
  · rw [dysonBandPhaseInverseRadius,min_eq_right (by linarith only [hq1])]
    have hInv : 0 ≤ q⁻¹ := inv_nonneg.mpr hq.le
    norm_num only [one_div,inv_div,inv_one]
    linarith only [hInv]

theorem dyson_mixed_steep_pole_pair_le {m : ℕ}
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
    (hCross₁ : q/2 ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z‖)
    (hCross₂ : r/2 ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x w‖) :
    ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) w)⁻¹‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖w-z‖^2 ≤
        64*(1+q⁻¹)*(1+r⁻¹)*(1+(Real.log (‖w-conj z‖/‖w-z‖))^2) := by
  let F₁ := finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x
  let F₂ := finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x
  let R := dysonBandPhaseInverseRadius q
  let S := dysonBandPhaseInverseRadius r
  let K := ‖(deriv F₁ w)⁻¹‖*‖(deriv F₂ z)⁻¹‖/‖w-z‖^2
  let B := 1+(Real.log (‖w-conj z‖/‖w-z‖))^2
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
  have hOpposite₁ : R ≤ ‖F₁ w-F₁ z‖ := (min_le_left _ _).trans hCross₁
  have hOpposite₂ : S ≤ ‖F₂ z-F₂ w‖ := (min_le_left _ _).trans hCross₂
  have hPair := dyson_mixed_inverse_phase_gradient_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hw hz hR hS hMargin₁ hMargin₂ hCritical₁ hCritical₂ hOpposite₁ hOpposite₂
  have hScaled : R*S*K ≤ 4*B := by convert hPair using 1;ring
  have hK : K=(R*S*K)*(R⁻¹*S⁻¹) := by
    field_simp [hR.ne',hS.ne']
  have hInv := mul_le_mul (inv_dysonBandPhaseInverseRadius_le hq) (inv_dysonBandPhaseInverseRadius_le hr)
    (inv_nonneg.mpr hS.le) (by positivity : 0 ≤ 4*(1+q⁻¹))
  calc
    K ≤ (4*B)*(R⁻¹*S⁻¹) := by
      rw [hK]
      exact mul_le_mul_of_nonneg_right hScaled (mul_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hS.le))
    _ ≤ (4*B)*((4*(1+q⁻¹))*(4*(1+r⁻¹))) :=
      mul_le_mul_of_nonneg_left hInv (by dsimp only [B];positivity)
    _ = _ := by dsimp only [B];ring

end
end AggarwalHuang
