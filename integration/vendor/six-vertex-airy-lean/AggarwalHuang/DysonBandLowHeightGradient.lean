import AggarwalHuang.DysonMorseComplementLowHeight
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A uniform low-height gradient bound throughout a half-integer phase band
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem quarter_le_height_mul_norm_phaseDeriv_of_phaseBand_small_height {n : ℕ}
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hSmall : v ≤ Real.sqrt t/4) (E : ℝ) (k : ℕ)
    (hBand : |(finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    (1/4:ℝ) ≤ v*‖(stieltjesSpectralPoint u v-(E:ℂ))/(t:ℂ)+
      ∑ i,(stieltjesSpectralPoint u v-(x i:ℂ))⁻¹‖ := by
  let G := (stieltjesSpectralPoint u v-(E:ℂ))/(t:ℂ)+
    ∑ i,(stieltjesSpectralPoint u v-(x i:ℂ))⁻¹
  by_contra! hGrad
  have hImDef := im_finiteDysonPhase_gradient_spectralPoint_eq_mass_defect x t E u v
  change G.im=v*(t⁻¹-dysonHeightMass x u v) at hImDef
  have hIm := mul_le_mul_of_nonneg_left (abs_le.mp (Complex.abs_im_le_norm G)).1 hv.le
  rw [hImDef] at hIm
  have hSq := (sq_le_sq₀ hv.le (by positivity : 0 ≤ Real.sqrt t/4)).mpr hSmall
  rw [div_pow,Real.sq_sqrt ht.le] at hSq
  norm_num at hSq
  have hTime : v^2*t⁻¹ ≤ (1/16:ℝ) := by
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ ht).mpr
    linarith only [hSq]
  have hMass : v^2*dysonHeightMass x u v ≤ (5/16:ℝ) := by
    change v*‖G‖ < (1/4:ℝ) at hGrad
    nlinarith only [hIm,hTime,hGrad]
  have hDrift := abs_phase_arg_drift_sum_le_of_mass_height_sq x hv hMass
  have hEq := im_finiteDysonPhase_sub_count_eq_gradient_arg_drift_sum x t E u v
  dsimp only at hEq
  change (finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im-
    Real.pi*(gueCountAbove u x:ℝ)=v*G.re+_ at hEq
  have hBound : |(finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im-
      Real.pi*(gueCountAbove u x:ℝ)| ≤ v*‖G‖+(5/8:ℝ) := by
    rw [hEq]
    apply (abs_add_le _ _).trans
    apply add_le_add _ hDrift
    rw [abs_mul,abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm G) hv.le
  let c := gueCountAbove u x
  have hGap : (1/2:ℝ) ≤ |(k:ℝ)+1/2-(c:ℝ)| := by
    rcases le_or_gt c k with h|h
    · have hC : (c:ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith only [hC])]
      linarith only [hC]
    · have hC : (k:ℝ)+1 ≤ c := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith only [hC])]
      linarith only [hC]
  have hTriangle := abs_sub_le (Real.pi*((k:ℝ)+1/2))
    (finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im (Real.pi*(c:ℝ))
  have hLhs : |Real.pi*((k:ℝ)+1/2)-Real.pi*(c:ℝ)|=
      Real.pi*|(k:ℝ)+1/2-(c:ℝ)| := by
    rw [←mul_sub,abs_mul,abs_of_pos Real.pi_pos]
  rw [hLhs] at hTriangle
  have hBand' : |Real.pi*((k:ℝ)+1/2)-
      (finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im| ≤ 1/2 := by
    rw [abs_sub_comm]
    exact hBand
  have hPiGap := mul_le_mul_of_nonneg_left hGap Real.pi_pos.le
  change Real.pi*|(k:ℝ)+1/2-(c:ℝ)| ≤ _ at hTriangle
  have hPi := Real.pi_gt_three
  change v*‖G‖ < (1/4:ℝ) at hGrad
  change |(finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im-
    Real.pi*(c:ℝ)| ≤ _ at hBound
  nlinarith only [hTriangle,hPiGap,hPi,hGrad,hBand',hBound]

theorem quarter_le_height_mul_norm_deriv_phase_of_phaseBand_small_height {n : ℕ}
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hSmall : v ≤ Real.sqrt t/4) (E : ℝ) (k : ℕ)
    (hBand : |(finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    (1/4:ℝ) ≤ v*‖deriv (finiteDysonPhase t E x) (stieltjesSpectralPoint u v)‖ := by
  have hSlit (i : Fin n) : stieltjesSpectralPoint u v-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,
      stieltjesSpectralPoint_im,sub_zero] using hv.ne'))
  rw [(hasDerivAt_finiteDysonPhase x ht E (stieltjesSpectralPoint u v) hSlit).deriv]
  exact quarter_le_height_mul_norm_phaseDeriv_of_phaseBand_small_height x ht hv hSmall E k hBand

theorem quarter_le_im_mul_norm_deriv_phase_of_phaseBand_small_im {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 < w.im)
    (hSmall : w.im ≤ Real.sqrt t/4) (E : ℝ) (k : ℕ)
    (hBand : |(finiteDysonPhase t E x w).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    (1/4:ℝ) ≤ w.im*‖deriv (finiteDysonPhase t E x) w‖ := by
  have hW : stieltjesSpectralPoint w.re w.im=w := by
    unfold stieltjesSpectralPoint
    simp only [Complex.re_add_im]
  have hP : |(finiteDysonPhase t E x (stieltjesSpectralPoint w.re w.im)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := by rw [hW]; exact hBand
  have h := quarter_le_height_mul_norm_deriv_phase_of_phaseBand_small_height x ht hw hSmall E k hP
  rwa [hW] at h

end
end AggarwalHuang
