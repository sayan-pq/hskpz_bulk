import AggarwalHuang.DampedMorseFarDomination

/-! # Integrable scalar envelopes for principal endpoint phase kernels -/
namespace AggarwalHuang
noncomputable section
set_option maxHeartbeats 1200000

theorem undamped_morse_far_half_quartic_domination {C q r R V B : ℝ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hr : 0 < r) (hR : 0 < R) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hPair : R*dysonBandPhaseInverseRadius r*V ≤ (4*C*(1+r))^2)
    (hCut : B ≤ 300*C*(1+r)) :
    Real.exp (-q-r)*V*B ≤ (19200*C^3/R)*halfExponentialQuarticPoleWeight r := by
  let S := dysonBandPhaseInverseRadius r
  have hS : 0 < S := dysonBandPhaseInverseRadius_pos hr
  have hDivide : S*V ≤ (4*C*(1+r))^2/R :=
    (le_div_iff₀ hR).mpr (by dsimp only [S];nlinarith only [hPair])
  have hCancel : S⁻¹*(S*V)=V := by field_simp [hS.ne']
  have hBare : V ≤ 4*(1+r⁻¹)*((4*C*(1+r))^2/R) := by
    rw [←hCancel]
    exact mul_le_mul (inv_dysonBandPhaseInverseRadius_le hr) hDivide (mul_nonneg hS.le hV) (by positivity)
  have hExp : Real.exp (-q-r) ≤ Real.exp (-r/2) := Real.exp_le_exp.mpr (by linarith only [hq,hr])
  have hVB := mul_le_mul hBare hCut hB (by positivity)
  have hAll := mul_le_mul hExp hVB (mul_nonneg hV hB) (Real.exp_nonneg _)
  have hPow : (1+r)^3 ≤ (1+r)^4 := pow_le_pow_right₀ (by linarith only [hr]) (by norm_num)
  calc
    _ ≤ Real.exp (-r/2)*(4*(1+r⁻¹)*((4*C*(1+r))^2/R)*(300*C*(1+r))) := by
      simpa only [mul_assoc] using hAll
    _ = (19200*C^3/R)*Real.exp (-r/2)*(1+r⁻¹)*(1+r)^3 := by ring
    _ ≤ (19200*C^3/R)*Real.exp (-r/2)*(1+r⁻¹)*(1+r)^4 :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by unfold halfExponentialQuarticPoleWeight;ring

theorem undamped_phase_shifted_log_half_quartic_domination {C q r V B L : ℝ}
    (hC : 11 ≤ C) (hq : 0 < q) (hr : 0 < r) (hV : 0 ≤ V) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hPair : dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius r*V ≤ (8*C*(1+q)*(1+r))^2)
    (hCut : B ≤ 5*C+22*(q+r)+L) :
    Real.exp (-q-r)*V*B ≤ 8192*C^2*halfExponentialQuarticPoleWeight q*
      halfExponentialQuarticPoleWeight r*(C+L) := by
  let S := dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius r
  have hS : 0 < S := mul_pos (dysonBandPhaseInverseRadius_pos hq) (dysonBandPhaseInverseRadius_pos hr)
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hDivide : S*V ≤ (8*C*(1+q)*(1+r))^2 := hPair
  have hInv : S⁻¹ ≤ (4*(1+q⁻¹))*(4*(1+r⁻¹)) := by
    dsimp only [S]
    rw [mul_inv_rev]
    simpa only [mul_comm] using mul_le_mul (inv_dysonBandPhaseInverseRadius_le hq)
      (inv_dysonBandPhaseInverseRadius_le hr) (inv_nonneg.mpr (dysonBandPhaseInverseRadius_pos hr).le)
      (by positivity : 0 ≤ 4*(1+q⁻¹))
  have hCancel : S⁻¹*(S*V)=V := by field_simp [hS.ne']
  have hBare : V ≤ (4*(1+q⁻¹))*(4*(1+r⁻¹))*(8*C*(1+q)*(1+r))^2 := by
    rw [←hCancel]
    exact mul_le_mul hInv hDivide (mul_nonneg hS.le hV) (by positivity)
  have hCut' : B ≤ 8*(C+L)*(1+q)*(1+r) := by
    have hCL : 0 ≤ C+L := by positivity
    have hqr := mul_nonneg hq.le hr.le
    have hLq := mul_nonneg hL hq.le
    have hLr := mul_nonneg hL hr.le
    have hCLqr := mul_nonneg hCL hqr
    nlinarith only [hCut,hC,hq,hr,hL,hLq,hLr,hCLqr]
  have hVB := mul_le_mul hBare hCut' hB (by positivity)
  have hExp : Real.exp (-q-r) ≤ Real.exp (-q/2)*Real.exp (-r/2) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hq,hr])
  have hAll := mul_le_mul hExp hVB (mul_nonneg hV hB) (by positivity)
  have hqPow : (1+q)^3 ≤ (1+q)^4 := pow_le_pow_right₀ (by linarith only [hq]) (by norm_num)
  have hrPow : (1+r)^3 ≤ (1+r)^4 := pow_le_pow_right₀ (by linarith only [hr]) (by norm_num)
  have hPow := mul_le_mul hqPow hrPow (by positivity : 0 ≤ (1+r)^3) (by positivity : 0 ≤ (1+q)^4)
  calc
    _ ≤ (Real.exp (-q/2)*Real.exp (-r/2))*
      ((4*(1+q⁻¹))*(4*(1+r⁻¹))*(8*C*(1+q)*(1+r))^2*(8*(C+L)*(1+q)*(1+r))) := by
      simpa only [mul_assoc] using hAll
    _ = (8192*C^2*Real.exp (-q/2)*(1+q⁻¹)*Real.exp (-r/2)*(1+r⁻¹)*(C+L))*
        ((1+q)^3*(1+r)^3) := by ring
    _ ≤ (8192*C^2*Real.exp (-q/2)*(1+q⁻¹)*Real.exp (-r/2)*(1+r⁻¹)*(C+L))*
        ((1+q)^4*(1+r)^4) := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by unfold halfExponentialQuarticPoleWeight;ring

end
end AggarwalHuang
