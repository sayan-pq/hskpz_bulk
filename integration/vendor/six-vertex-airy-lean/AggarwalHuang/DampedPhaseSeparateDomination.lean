import AggarwalHuang.DampedPhaseQuarticDomination

/-! # Separate pole-pair and endpoint-log factors in damped domination -/
namespace AggarwalHuang
open Complex
noncomputable section
set_option maxHeartbeats 1400000

theorem norm_damped_phase_kernel_le_separate_half_quartic {δ C J C₀ q r : ℝ}
    (hC : 11 ≤ C) (hJ : 11 ≤ J) (hq : 0 < q) (hr : 0 < r) {w v z g₁ g₂ A B : ℂ}
    (hData : ExponentialCutFarGeometryData δ C₀ J (J+11*(q+r)) (1+(q+r)/4) w v z)
    (hPhase : (A-B).re=C₀-q-r)
    (hPair : dysonBandPhaseInverseRadius q*dysonBandPhaseInverseRadius r*
      ‖g₁‖*‖g₂‖/‖w-v‖^2 ≤ (8*C*(1+q)*(1+r))^2) :
    ‖g₁*g₂*Complex.exp (A-B)*exponentialArmLogCut δ w v z/(w-v)^2‖ ≤
      36864*Real.exp 2*C^2*J*halfExponentialQuarticPoleWeight q*halfExponentialQuarticPoleWeight r := by
  let V := ‖g₁‖*‖g₂‖
  let D := ‖w-v‖
  let Q := dysonBandPhaseInverseRadius q
  let R := dysonBandPhaseInverseRadius r
  have hQ : 0 < Q := dysonBandPhaseInverseRadius_pos hq
  have hR : 0 < R := dysonBandPhaseInverseRadius_pos hr
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hJ0 : 0 ≤ J := by linarith only [hJ]
  have hPair' : Q*R*(V/D^2) ≤ (8*C*(1+q)*(1+r))^2 := by
    convert hPair using 1
    dsimp only [Q,R,V,D]
    ring
  have hInv : Q⁻¹*R⁻¹ ≤ 16*(1+q⁻¹)*(1+r⁻¹) := by
    have h := mul_le_mul (inv_dysonBandPhaseInverseRadius_le hq) (inv_dysonBandPhaseInverseRadius_le hr)
      (inv_nonneg.mpr hR.le) (by positivity : 0 ≤ 4*(1+q⁻¹))
    exact h.trans_eq (by ring)
  have hCancel : Q⁻¹*R⁻¹*(Q*R)=1 := by field_simp [hQ.ne',hR.ne']
  have hBare : V/D^2 ≤ (16*(1+q⁻¹)*(1+r⁻¹))*((8*C*(1+q)*(1+r))^2) := by
    calc
      _ = (Q⁻¹*R⁻¹)*(Q*R*(V/D^2)) := by rw [←mul_assoc,hCancel,one_mul]
      _ ≤ _ := mul_le_mul hInv hPair' (by dsimp only [Q,R,V,D];positivity) (by positivity)
  have hCut := normalized_cut_half_decay_factorized hJ hq.le hr.le hData
  have hNorm : ‖g₁*g₂*Complex.exp (A-B)*exponentialArmLogCut δ w v z/(w-v)^2‖=
      (V/D^2)*(Real.exp (-q-r)*Real.exp C₀*‖exponentialArmLogCut δ w v z‖) := by
    rw [norm_div,norm_pow,norm_mul,norm_mul,norm_mul,Complex.norm_exp,hPhase,
      show C₀-q-r=(-q-r)+C₀ by ring,Real.exp_add]
    dsimp only [V,D]
    ring
  rw [hNorm]
  have h := mul_le_mul hBare hCut (by positivity)
    (by positivity : 0 ≤ 16*(1+q⁻¹)*(1+r⁻¹)*((8*C*(1+q)*(1+r))^2))
  have hQ3 : (1+q)^3 ≤ (1+q)^4 := pow_le_pow_right₀ (by linarith only [hq] : 1 ≤ 1+q) (by norm_num)
  have hR3 : (1+r)^3 ≤ (1+r)^4 := pow_le_pow_right₀ (by linarith only [hr] : 1 ≤ 1+r) (by norm_num)
  calc
    _ ≤ (16*(1+q⁻¹)*(1+r⁻¹))*((8*C*(1+q)*(1+r))^2)*
        (36*Real.exp 2*J*Real.exp (-q/2)*Real.exp (-r/2)*(1+q)*(1+r)) := h
    _ = (36864*Real.exp 2*C^2*J*Real.exp (-q/2)*Real.exp (-r/2)*(1+q⁻¹)*(1+r⁻¹))*
        ((1+q)^3*(1+r)^3) := by ring
    _ ≤ (36864*Real.exp 2*C^2*J*Real.exp (-q/2)*Real.exp (-r/2)*(1+q⁻¹)*(1+r⁻¹))*
        ((1+q)^4*(1+r)^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hQ3 hR3 (by positivity) (by positivity)
    _ = _ := by dsimp only [halfExponentialQuarticPoleWeight];ring

end
end AggarwalHuang
