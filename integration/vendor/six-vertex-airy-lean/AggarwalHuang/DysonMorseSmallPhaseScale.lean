import AggarwalHuang.DysonBandMorseScale
import AggarwalHuang.DysonMorseDiskPoleOmission

/-!
# Fixed local Morse disks at a polynomial phase cutoff

The genuine phase-band Hessian lower bound gives a uniform disk size
for both unit and compatible directions. The numerical cutoff includes
the full local interval of ten disk radii.
-/

namespace AggarwalHuang

open Complex

noncomputable section

theorem morse_scaled_radius_le_height_div_25600 {H d : ℂ} {P v r : ℝ}
    (hP : 100000 ≤ P) (hv : 0 < v)
    (hMorse : 1 ≤ 5*v^2*‖H‖) (hd : (6/7:ℝ) ≤ ‖d‖)
    (hScale : ‖H*d^2/2‖*r^2=(P^2)⁻¹) : r ≤ v/25600 := by
  have hD : (36/49:ℝ) ≤ ‖d‖^2 := by nlinarith only [hd,sq_nonneg (‖d‖-6/7)]
  have hκ : ‖H*d^2/2‖=‖H‖*‖d‖^2/2 := by simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  have hMD := mul_le_mul_of_nonneg_right hMorse (by norm_num : (0:ℝ)≤36/49)
  have hDD := mul_le_mul_of_nonneg_left hD (by positivity : (0:ℝ)≤5*v^2*‖H‖)
  have hLower : (1/14:ℝ) ≤ ‖H*d^2/2‖*v^2 := by
    rw [hκ]
    nlinarith only [hMD,hDD]
  have hTimes := mul_le_mul_of_nonneg_right hLower (sq_nonneg r)
  have hScaleTimes := congrArg (fun z : ℝ => z*v^2) hScale
  have hR2 : r^2 ≤ 14*(P^2)⁻¹*v^2 := by nlinarith only [hTimes,hScaleTimes]
  have hP0 : 0 < P := by linarith only [hP]
  have hBudget : 14*(25600:ℝ)^2*(P^2)⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv]
    apply (div_le_one (sq_pos_of_pos hP0)).mpr
    nlinarith only [hP,sq_nonneg (P-100000)]
  have hScaled := mul_le_mul_of_nonneg_right hR2 (sq_nonneg (25600:ℝ))
  have hVScaled := mul_le_mul_of_nonneg_right hBudget (sq_nonneg v)
  nlinarith only [hScaled,hVScaled,hv]

theorem dysonMorse_scaled_radius_le_height_div_25600 {n : ℕ}
    (x : Fin n → ℝ) {t u v P r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (k : ℕ) (hP : 100000 ≤ P) {d : ℂ} (hd : (6/7:ℝ) ≤ ‖d‖)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hScale : ‖dysonSaddleHessian x u v*d^2/2‖*r^2=(P^2)⁻¹) : r ≤ v/25600 :=
  morse_scaled_radius_le_height_div_25600 hP hv
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand) hd hScale

theorem dysonMorse_small_phase_disk_containment {n : ℕ}
    (x : Fin n → ℝ) {t u v P r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (k : ℕ) (hP : 100000 ≤ P) (hr : 0 ≤ r) {p d : ℂ}
    (hdLower : (6/7:ℝ) ≤ ‖d‖) (hdUpper : ‖d‖ ≤ 8/7) (hp : ‖p‖ ≤ 10*r)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hScale : ‖dysonSaddleHessian x u v*d^2/2‖*r^2=(P^2)⁻¹) :
    (‖p‖+r)*‖d‖ ≤ v/1600 :=
  dysonMorse_disk_containment_of_small_scale hr hp hdUpper
    (dysonMorse_scaled_radius_le_height_div_25600 x ht hv k hP hdLower hBand hScale)

end
end AggarwalHuang
