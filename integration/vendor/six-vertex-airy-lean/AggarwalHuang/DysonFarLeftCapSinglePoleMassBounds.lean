import AggarwalHuang.DysonFarLeftSecondCapCrossAlgebra

/-! # Actual far-cap point bounds retaining the true single-pole masses -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000

theorem norm_dyson_combined_cross_far_left_cap_first_le_with_single_pole_masses {n : ℕ}
    (x : Fin n → ℝ) {t a b L : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hL : 0 < L) (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (cR cL : ℝ) (cap z : ℂ)
    (hCapNodes : ∀ i,cap ≠ (x i:ℂ)) (hZNodes : ∀ i,z ≠ (x i:ℂ))
    (hCapA : cap.re ≤ (GA.path cap.im).re) (hCapB : cap.re ≤ (GB.path cap.im).re)
    (hRCap : cap.re < cR) (hRZ : z.re < cR) (hLCap : cL < cap.re) (hLZ : cL < z.re)
    (hExtA : BA+L/2 ≤ |cap.re|) (hExtB : BB+L/2 ≤ |cap.re|)
    (hGap : L/2 ≤ ‖cap-z‖)
    (hOffA : (GA.path z.im).re ≠ z.re) (hOffB : (GB.path z.im).re ≠ z.re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
    let R := Real.exp (((a-b)/t)*(BB+|(a+b)/2|))
    ‖dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL cap z‖ ≤
      (4*C/L^2)*(‖(Fa z)⁻¹‖*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+
        ‖(Fb cap)⁻¹‖*(R*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z)) := by
  intro Fa Fb C R
  let Ja := gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a cap z
  let Jb := gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b cap z
  let ρ := 2/L
  have hρ : 0 ≤ ρ := by dsimp only [ρ];positivity
  have hR : 0 ≤ R := Real.exp_nonneg _
  have hNe : cap ≠ z := by
    intro he
    rw [he,sub_self,norm_zero] at hGap
    linarith only [hGap,hL]
  have hJa : ‖Ja‖ ≤ ρ*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z := by
    have h := GA.gaussian_twoPole_oneExterior_integral_norm_le hBA hVA hMA (dysonStartingPolynomial x) ht a
      (show 0 < L/2 by positivity) cap z hExtA hOffA hNe
    convert h using 1
    dsimp only [ρ]
    ring
  have hJb : ‖Jb‖ ≤ ρ*gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z := by
    have h := GB.gaussian_twoPole_oneExterior_integral_norm_le hBB hVB hMB (dysonStartingPolynomial x) ht b
      (show 0 < L/2 by positivity) cap z hExtB hOffB hNe
    convert h using 1
    dsimp only [ρ]
    ring
  have hEq := dyson_combined_cross_left_cap_first_eq x GA GB t a b cR cL cap z
    hCapNodes hZNodes hNe hCapA hCapB hRCap hRZ hLCap hLZ
  have hColor : ¬(GB.path z.im).re < z.re → ‖Fb z/Fa z‖ ≤ R := by
    intro hc
    exact norm_dyson_gaussian_observation_ratio_le_left x ht hab z hZNodes
      ((not_lt.mp hc).trans ((le_abs_self _).trans (hBB z.im)))
  let T0 := Ja/Fa z
  let T1 := Ja*(Fb z/Fa z)*(Fb cap)⁻¹*(if (GB.path z.im).re < z.re then 0 else 1)
  let T2 := Jb*(Fb cap)⁻¹*(if (GA.path z.im).re < z.re then 1 else 0)
  have hT0 : ‖T0‖=‖Ja‖*‖(Fa z)⁻¹‖ := by dsimp only [T0];rw [div_eq_mul_inv,norm_mul]
  have hT1 : ‖T1‖ ≤ ‖Ja‖*R*‖(Fb cap)⁻¹‖ := by
    by_cases hc : (GB.path z.im).re < z.re
    · simp only [T1,if_pos hc,mul_zero,norm_zero]
      positivity
    · simp only [T1,if_neg hc,mul_one,norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hColor hc) (norm_nonneg _)) (norm_nonneg _)
  have hT2 : ‖T2‖ ≤ ‖Jb‖*‖(Fb cap)⁻¹‖ := by
    by_cases hc : (GA.path z.im).re < z.re
    · simp only [T2,if_pos hc,mul_one,norm_mul,le_refl]
    · simp only [T2,if_neg hc,mul_zero,norm_zero]
      positivity
  have hNum : ‖T0-T1+T2‖ ≤ ‖Ja‖*‖(Fa z)⁻¹‖+‖(Fb cap)⁻¹‖*(R*‖Ja‖+‖Jb‖) := by
    have h₁ := norm_add_le (T0-T1) T2
    have h₂ := norm_sub_le T0 T1
    rw [hT0] at h₂
    nlinarith only [h₁,h₂,hT1,hT2]
  have hMain : ‖Ja‖*‖(Fa z)⁻¹‖+‖(Fb cap)⁻¹‖*(R*‖Ja‖+‖Jb‖) ≤
      ρ*(‖(Fa z)⁻¹‖*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+
        ‖(Fb cap)⁻¹‖*(R*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z)) := by
    have h₁ := mul_le_mul_of_nonneg_right hJa (norm_nonneg ((Fa z)⁻¹))
    have h₂ := mul_le_mul_of_nonneg_left hJa hR
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₂ hJb) (norm_nonneg ((Fb cap)⁻¹))
    have h := add_le_add h₁ h₃
    convert h using 1
    ring
  have hCoeff : ‖-(2*Real.pi*I:ℂ)*(t:ℂ)^2/(cap-z)‖ ≤ C*ρ := by
    rw [norm_div]
    have hCEq : ‖-(2*Real.pi*I:ℂ)*(t:ℂ)^2‖=C := by simp only [C,norm_mul,norm_neg]
    rw [hCEq]
    have h := div_le_div_of_nonneg_left (norm_nonneg ((2*Real.pi*I:ℂ)*(t:ℂ)^2))
      (show 0 < L/2 by positivity) hGap
    convert h using 1
    dsimp only [ρ]
    ring
  change dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL cap z=
    (-(2*Real.pi*I:ℂ)*(t:ℂ)^2/(cap-z))*(T0-T1+T2) at hEq
  rw [hEq,norm_mul]
  have hFinal := mul_le_mul hCoeff (hNum.trans hMain) (norm_nonneg _)
    (mul_nonneg (norm_nonneg ((2*Real.pi*I:ℂ)*(t:ℂ)^2)) hρ)
  exact hFinal.trans_eq (by dsimp only [ρ];simp only [div_eq_mul_inv];ring)

theorem norm_dyson_combined_cross_far_left_cap_second_le_with_single_pole_masses {n : ℕ}
    (x : Fin n → ℝ) {t a b L : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hL : 0 < L) (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (cR cL : ℝ) (cap z : ℂ)
    (hCapNodes : ∀ i,cap ≠ (x i:ℂ)) (hZNodes : ∀ i,z ≠ (x i:ℂ))
    (hCapA : cap.re ≤ (GA.path cap.im).re) (hCapB : cap.re ≤ (GB.path cap.im).re)
    (hRCap : cap.re < cR) (hRZ : z.re < cR) (hLCap : cL < cap.re) (hLZ : cL < z.re)
    (hCapNonpos : cap.re ≤ 0)
    (hExtA : BA+L/2 ≤ |cap.re|) (hExtB : BB+L/2 ≤ |cap.re|)
    (hGap : L/2 ≤ ‖cap-z‖)
    (hOffA : (GA.path z.im).re ≠ z.re) (hOffB : (GB.path z.im).re ≠ z.re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
    let R0 := Real.exp (((a-b)/t)*|(a+b)/2|)
    let R := Real.exp (((a-b)/t)*(BA+|(a+b)/2|))
    ‖dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z cap‖ ≤
      (4*C/L^2)*(R0*‖(Fb z)⁻¹‖*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+
        ‖(Fa cap)⁻¹‖*(gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+R*gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z)) := by
  intro Fa Fb C R0 R
  let Ja := gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a cap z
  let Jb := gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b cap z
  let ρ := 2/L
  have hρ : 0 ≤ ρ := by dsimp only [ρ];positivity
  have hR0 : 0 ≤ R0 := Real.exp_nonneg _
  have hR : 0 ≤ R := Real.exp_nonneg _
  have hNe : cap ≠ z := by
    intro he
    rw [he,sub_self,norm_zero] at hGap
    linarith only [hGap,hL]
  have hJa : ‖Ja‖ ≤ ρ*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z := by
    have h := GA.gaussian_twoPole_oneExterior_integral_norm_le hBA hVA hMA (dysonStartingPolynomial x) ht a
      (show 0 < L/2 by positivity) cap z hExtA hOffA hNe
    convert h using 1
    dsimp only [ρ]
    ring
  have hJb : ‖Jb‖ ≤ ρ*gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z := by
    have h := GB.gaussian_twoPole_oneExterior_integral_norm_le hBB hVB hMB (dysonStartingPolynomial x) ht b
      (show 0 < L/2 by positivity) cap z hExtB hOffB hNe
    convert h using 1
    dsimp only [ρ]
    ring
  have hCapRatio : ‖Fb cap/Fa cap‖ ≤ R0 := by
    simpa only [zero_add] using norm_dyson_gaussian_observation_ratio_le_left x ht hab cap hCapNodes hCapNonpos
  have hEq := dyson_combined_cross_left_cap_second_eq x GA GB t a b cR cL cap z
    hCapNodes hZNodes hNe hCapA hCapB hRCap hRZ hLCap hLZ
  have hColor : (GA.path z.im).re < z.re → ‖Fa z/Fb z‖ ≤ R := by
    intro hc
    exact norm_dyson_gaussian_observation_ratio_le_right x ht hab z hZNodes
      ((neg_le_of_abs_le (hBA z.im)).trans hc.le)
  let T0 := Ja*(Fb cap/Fa cap)*(Fb z)⁻¹
  let T1 := Ja*(Fa cap)⁻¹*(if (GB.path z.im).re < z.re then 0 else 1)
  let T2 := Jb*(Fa cap)⁻¹*(Fa z/Fb z)*(if (GA.path z.im).re < z.re then 1 else 0)
  have hT0 : ‖T0‖ ≤ ‖Ja‖*R0*‖(Fb z)⁻¹‖ := by
    dsimp only [T0]
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCapRatio (norm_nonneg _)) (norm_nonneg _)
  have hT1 : ‖T1‖ ≤ ‖Ja‖*‖(Fa cap)⁻¹‖ := by
    by_cases hc : (GB.path z.im).re < z.re
    · simp only [T1,if_pos hc,mul_zero,norm_zero];positivity
    · simp only [T1,if_neg hc,mul_one,norm_mul,le_refl]
  have hT2 : ‖T2‖ ≤ ‖Jb‖*‖(Fa cap)⁻¹‖*R := by
    by_cases hc : (GA.path z.im).re < z.re
    · simp only [T2,if_pos hc,mul_one,norm_mul]
      exact mul_le_mul_of_nonneg_left (hColor hc) (by positivity)
    · simp only [T2,if_neg hc,mul_zero,norm_zero];positivity
  have hNum : ‖T0-T1+T2‖ ≤ ‖Ja‖*R0*‖(Fb z)⁻¹‖+‖(Fa cap)⁻¹‖*(‖Ja‖+R*‖Jb‖) := by
    have h₁ := norm_add_le (T0-T1) T2
    have h₂ := norm_sub_le T0 T1
    nlinarith only [h₁,h₂,hT0,hT1,hT2]
  have hMain : ‖Ja‖*R0*‖(Fb z)⁻¹‖+‖(Fa cap)⁻¹‖*(‖Ja‖+R*‖Jb‖) ≤
      ρ*(R0*‖(Fb z)⁻¹‖*gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+
        ‖(Fa cap)⁻¹‖*(gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z+R*gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z)) := by
    have h₁ := mul_le_mul_of_nonneg_right hJa (mul_nonneg hR0 (norm_nonneg ((Fb z)⁻¹)))
    have h₂ := mul_le_mul_of_nonneg_left hJb hR
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add hJa h₂) (norm_nonneg ((Fa cap)⁻¹))
    have h := add_le_add h₁ h₃
    convert h using 1
    all_goals ring
  have hCoeff : ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2/(z-cap)‖ ≤ C*ρ := by
    rw [norm_div,norm_sub_rev]
    have h := div_le_div_of_nonneg_left (norm_nonneg ((2*Real.pi*I:ℂ)*(t:ℂ)^2))
      (show 0 < L/2 by positivity) hGap
    convert h using 1
    dsimp only [ρ]
    ring
  change dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z cap=
    ((2*Real.pi*I:ℂ)*(t:ℂ)^2/(z-cap))*(T0-T1+T2) at hEq
  rw [hEq,norm_mul]
  have hFinal := mul_le_mul hCoeff (hNum.trans hMain) (norm_nonneg _)
    (mul_nonneg (norm_nonneg ((2*Real.pi*I:ℂ)*(t:ℂ)^2)) hρ)
  exact hFinal.trans_eq (by dsimp only [ρ];simp only [div_eq_mul_inv];ring)

end
end AggarwalHuang
