import AggarwalHuang.DampedPhaseQuarticDomination

/-! # Half-decay domination after the actual local Morse Jacobian -/
namespace AggarwalHuang
open Complex
noncomputable section

theorem norm_damped_morse_far_kernel_le_half_quartic {δ C C₀ q r R : ℝ}
    (hC : 11 ≤ C) (hq : 0 ≤ q) (hqUpper : q ≤ 100) (hr : 0 < r) (hR : 0 < R)
    {w v z g₁ g₂ A B : ℂ}
    (hData : ExponentialCutFarGeometryData δ C₀ C (C+11*(q+r)) (1+(q+r)/4) w v z)
    (hPhase : (A-B).re=C₀-q-r)
    (hPair : R*dysonBandPhaseInverseRadius r*‖g₁‖*‖g₂‖/‖w-v‖^2 ≤
      (4*C*(1+r))^2) :
    ‖g₁*g₂*Complex.exp (A-B)*exponentialArmLogCut δ w v z/(w-v)^2‖ ≤
      (232704*Real.exp 2*C^3/R)*halfExponentialQuarticPoleWeight r := by
  let V := ‖g₁‖*‖g₂‖/‖w-v‖^2
  let S := dysonBandPhaseInverseRadius r
  have hS : 0 < S := dysonBandPhaseInverseRadius_pos hr
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hScaled : R*S*V ≤ (4*C*(1+r))^2 := by
    convert hPair using 1
    dsimp only [V,S]
    ring
  have hDivide : S*V ≤ (4*C*(1+r))^2/R :=
    (le_div_iff₀ hR).mpr (by nlinarith only [hScaled])
  have hCancel : S⁻¹*(S*V)=V := by field_simp [hS.ne']
  have hBare : V ≤ (4*(1+r⁻¹))*((4*C*(1+r))^2/R) := by
    rw [←hCancel]
    exact mul_le_mul (inv_dysonBandPhaseInverseRadius_le hr) hDivide
      (by dsimp only [V,S];positivity) (by positivity)
  have hCut := normalized_cut_half_decay_factorized hC hq hr.le hData
  have hSmall : Real.exp (-q/2)*(1+q) ≤ 101 := by
    have hExp : Real.exp (-q/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hq])
    have h := mul_le_mul_of_nonneg_right hExp (by linarith only [hq] : 0 ≤ 1+q)
    nlinarith only [h,hqUpper]
  have hCut' : Real.exp (-q-r)*Real.exp C₀*‖exponentialArmLogCut δ w v z‖ ≤
      3636*Real.exp 2*C*Real.exp (-r/2)*(1+r) := by
    have h := mul_le_mul_of_nonneg_left hSmall
      (by positivity : 0 ≤ 36*Real.exp 2*C*Real.exp (-r/2)*(1+r))
    exact hCut.trans (by nlinarith only [h])
  have hNorm : ‖g₁*g₂*Complex.exp (A-B)*exponentialArmLogCut δ w v z/(w-v)^2‖=
      V*(Real.exp (-q-r)*Real.exp C₀*‖exponentialArmLogCut δ w v z‖) := by
    rw [norm_div,norm_pow,norm_mul,norm_mul,norm_mul,Complex.norm_exp,hPhase,
      show C₀-q-r=(-q-r)+C₀ by ring,Real.exp_add]
    dsimp only [V]
    ring
  rw [hNorm]
  have h := mul_le_mul hBare hCut' (by positivity)
    (by positivity : 0 ≤ (4*(1+r⁻¹))*((4*C*(1+r))^2/R))
  have hPower : (1+r)^3 ≤ (1+r)^4 :=
    pow_le_pow_right₀ (by linarith only [hr] : 1 ≤ 1+r) (by norm_num)
  calc
    _ ≤ (4*(1+r⁻¹))*((4*C*(1+r))^2/R)*
        (3636*Real.exp 2*C*Real.exp (-r/2)*(1+r)) := h
    _ = (232704*Real.exp 2*C^3/R)*Real.exp (-r/2)*(1+r⁻¹)*(1+r)^3 := by ring
    _ ≤ (232704*Real.exp 2*C^3/R)*Real.exp (-r/2)*(1+r⁻¹)*(1+r)^4 := by
      exact mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = _ := by unfold halfExponentialQuarticPoleWeight;ring

end
end AggarwalHuang
