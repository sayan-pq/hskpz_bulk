import AggarwalHuang.DysonHalfPhaseGradientDefect

/-!
# A universal phase-gradient bound at small half-phase height

A half-integer phase cannot have both small height and small height-scaled
gradient. This holds at arbitrary upper points, without stationarity,
source support, or source separation assumptions.
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem abs_arg_drift_le_twice_height_sq_reciprocal {d v : ℝ}
    (hv : 0 < v) (hvd : v ≤ |d|) :
    |Complex.arg ((d:ℂ)+(v:ℂ)*I)-Complex.arg (d:ℂ)-v*d/(d^2+v^2)| ≤
      2*v^2*(d^2+v^2)⁻¹ := by
  have ha : 0 < |d| := hv.trans_le hvd
  have hD : 0 < d^2+v^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hSq : v^2 ≤ |d|^2 := (sq_le_sq₀ hv.le (abs_nonneg _)).mpr hvd
  have hDist : d^2+v^2 ≤ 2*|d|^2 := by rw [sq_abs] at hSq ⊢; linarith only [hSq]
  apply (abs_arg_upper_sub_real_sub_drift_le (abs_pos.mp ha) hv).trans
  rw [←div_eq_mul_inv]
  apply (div_le_div_iff₀ (pow_pos ha 3) hD).mpr
  have hA := mul_le_mul_of_nonneg_left hDist (pow_nonneg hv.le 3)
  have hB := mul_le_mul_of_nonneg_left hvd (by positivity : 0 ≤ 2*v^2*|d|^2)
  nlinarith only [hA,hB]

theorem abs_phase_arg_drift_sum_le_of_mass_height_sq {n : ℕ}
    (x : Fin n → ℝ) {u v : ℝ} (hv : 0 < v)
    (hMass : v^2*dysonHeightMass x u v ≤ (5/16:ℝ)) :
    |∑ i,(Complex.arg (stieltjesSpectralPoint u v-(x i:ℂ))-
      Complex.arg ((u-x i:ℝ):ℂ)-v*(u-x i)/dysonDistanceSq (u-x i) v)| ≤ (5/8:ℝ) := by
  let D := fun i : Fin n => dysonDistanceSq (u-x i) v
  have hD (i : Fin n) : 0 < D i := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hEach (i : Fin n) :
      |Complex.arg (stieltjesSpectralPoint u v-(x i:ℂ))-
        Complex.arg ((u-x i:ℝ):ℂ)-v*(u-x i)/(D i)| ≤ 2*v^2*(D i)⁻¹ := by
    have hInv : (D i)⁻¹ ≤ dysonHeightMass x u v :=
      Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hD j).le) (Finset.mem_univ i)
    have hMul := mul_le_mul_of_nonneg_left hInv (sq_nonneg v)
    have hDiv : v^2/(D i) ≤ (5/16:ℝ) := by rw [div_eq_mul_inv]; exact hMul.trans hMass
    have hSq : v^2 ≤ (u-x i)^2 := by
      have h := (div_le_iff₀ (hD i)).mp hDiv
      dsimp only [D,dysonDistanceSq] at h
      nlinarith only [h]
    have hAbs : v ≤ |u-x i| := by
      apply (sq_le_sq₀ hv.le (abs_nonneg _)).mp
      simpa only [sq_abs] using hSq
    have hArg := abs_arg_drift_le_twice_height_sq_reciprocal hv hAbs
    have hEq : stieltjesSpectralPoint u v-(x i:ℂ)=((u-x i:ℝ):ℂ)+(v:ℂ)*I := by
      unfold stieltjesSpectralPoint
      push_cast
      ring
    rw [hEq]
    exact hArg
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hEach i)
  have hEq : (∑ i,2*v^2*(D i)⁻¹)=2*(v^2*dysonHeightMass x u v) := by
    rw [←Finset.mul_sum]
    unfold dysonHeightMass
    ring
  rw [hEq] at hSum
  exact hSum.trans (by linarith only [hMass])

theorem quarter_le_height_mul_norm_phaseDeriv_of_halfPhase_small_height {n : ℕ}
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hSmall : v ≤ Real.sqrt t/4) (E : ℝ) (k : ℕ)
    (hPhase : (finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) :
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
  rw [hPhase,←mul_sub,abs_mul,abs_of_pos Real.pi_pos] at hBound
  have hPiGap := mul_le_mul_of_nonneg_left hGap Real.pi_pos.le
  change Real.pi*|(k:ℝ)+1/2-(c:ℝ)| ≤ _ at hBound
  have hPi := Real.two_le_pi
  change v*‖G‖ < (1/4:ℝ) at hGrad
  nlinarith only [hBound,hPiGap,hPi,hGrad]

theorem quarter_le_height_mul_norm_deriv_phase_of_halfPhase_small_height {n : ℕ}
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hSmall : v ≤ Real.sqrt t/4) (E : ℝ) (k : ℕ)
    (hPhase : (finiteDysonPhase t E x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) :
    (1/4:ℝ) ≤ v*‖deriv (finiteDysonPhase t E x) (stieltjesSpectralPoint u v)‖ := by
  have hSlit (i : Fin n) : stieltjesSpectralPoint u v-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,
      stieltjesSpectralPoint_im,sub_zero] using hv.ne'))
  rw [(hasDerivAt_finiteDysonPhase x ht E (stieltjesSpectralPoint u v) hSlit).deriv]
  exact quarter_le_height_mul_norm_phaseDeriv_of_halfPhase_small_height x ht hv hSmall E k hPhase

theorem quarter_le_im_mul_norm_deriv_phase_of_halfPhase_small_im {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : 0 < w.im)
    (hSmall : w.im ≤ Real.sqrt t/4) (E : ℝ) (k : ℕ)
    (hPhase : (finiteDysonPhase t E x w).im=Real.pi*((k:ℝ)+1/2)) :
    (1/4:ℝ) ≤ w.im*‖deriv (finiteDysonPhase t E x) w‖ := by
  have hW : stieltjesSpectralPoint w.re w.im=w := by
    unfold stieltjesSpectralPoint
    simp only [Complex.re_add_im]
  have hP : (finiteDysonPhase t E x (stieltjesSpectralPoint w.re w.im)).im=
      Real.pi*((k:ℝ)+1/2) := by rw [hW]; exact hPhase
  have h := quarter_le_height_mul_norm_deriv_phase_of_halfPhase_small_height x ht hw hSmall E k hP
  rwa [hW] at h

end
end AggarwalHuang
