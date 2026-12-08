import AggarwalHuang.DysonMixedPhaseLogDistance

/-! # Logarithmic distance to a fixed point on a shifted actual phase level -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1100000

theorem dyson_fixed_phase_point_log_distance_bound {n : ℕ} (x : Fin n → ℝ)
    {t E R h r : ℝ} (ht : 0 < t) (hR : 0 < R) (hh : 0 < h) (hE : |E| ≤ R)
    {w z c : ℂ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hwIm : h ≤ w.im) (hzIm : h ≤ z.im)
    (hPhase : finiteDysonPhase t E x w=c+(r:ℂ))
    (hr : r ≠ (finiteDysonPhase t E x z-c).re) :
    0 < ‖w-z‖ ∧ |Real.log ‖w-z‖| ≤
      max (Real.log (2*R)) (Real.log (2*R/t+(n:ℝ)/h))+
        |Real.log (|r-(finiteDysonPhase t E x z-c).re|)| := by
  let a := (finiteDysonPhase t E x z-c).re
  have hGap : 0 < |r-a| := abs_pos.mpr (sub_ne_zero.mpr hr)
  have hReal : (finiteDysonPhase t E x w-finiteDysonPhase t E x z).re=r-a := by
    rw [hPhase]
    dsimp only [a]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    ring
  have hGrad := norm_finiteDysonPhase_sub_le_on_upper_ball x ht hh hE hw hz hwIm hzIm
  have hRe := Complex.abs_re_le_norm (finiteDysonPhase t E x w-finiteDysonPhase t E x z)
  rw [hReal] at hRe
  have hGapBound := hRe.trans hGrad
  let L := 2*R/t+(n:ℝ)/h
  have hL : 0 < L := add_pos_of_pos_of_nonneg (div_pos (mul_pos (by norm_num) hR) ht)
    (div_nonneg (Nat.cast_nonneg n) hh.le)
  have hD : 0 < ‖w-z‖ := by
    by_contra! hZero
    have hZero' := le_antisymm hZero (norm_nonneg (w-z))
    rw [hZero',mul_zero] at hGapBound
    exact hGap.not_ge hGapBound
  have hLower := Real.log_le_log hGap hGapBound
  rw [Real.log_mul hL.ne' hD.ne'] at hLower
  have hUpper : Real.log ‖w-z‖ ≤ Real.log (2*R) :=
    Real.log_le_log hD ((norm_sub_le w z).trans (by linarith only [hw,hz]))
  refine ⟨hD,abs_le.mpr ⟨?_,?_⟩⟩
  · have hMax := le_max_right (Real.log (2*R)) (Real.log L)
    have hLogAbs := neg_abs_le (Real.log |r-a|)
    change -(max (Real.log (2*R)) (Real.log L)+|Real.log (|r-a|)|) ≤ Real.log ‖w-z‖
    linarith only [hLower,hMax,hLogAbs]
  · have hMax := le_max_left (Real.log (2*R)) (Real.log L)
    change Real.log ‖w-z‖ ≤ max (Real.log (2*R)) (Real.log L)+|Real.log (|r-a|)|
    linarith only [hUpper,hMax,abs_nonneg (Real.log |r-a|)]

theorem dyson_fixed_phase_point_log_distance_budget {n : ℕ} (x : Fin n → ℝ)
    {t E B H a r σ : ℝ} (ht : 0 < t) (hB : 1 ≤ B) (hH : 0 < H)
    (ha : 0 ≤ a) (hE : |E| ≤ B) (hr : 0 ≤ r) {w z c : ℂ}
    (hw : ‖w‖ ≤ B+r) (hz : ‖z‖ ≤ B+r)
    (hwIm : H*Real.exp (-a*r) ≤ w.im) (hzIm : H*Real.exp (-a*r) ≤ z.im)
    (hPhase : finiteDysonPhase t E x w=c+((σ*r:ℝ):ℂ))
    (hOff : σ*r ≠ (finiteDysonPhase t E x z-c).re) :
    |Real.log ‖w-z‖| ≤ max (Real.log (2*B)) (Real.log (2*B/t+(n:ℝ)/H))+
      (a+1)*r+|Real.log (|σ*r-(finiteDysonPhase t E x z-c).re|)| := by
  let L := 2*(B+r)/t+(n:ℝ)/(H*Real.exp (-a*r))
  let L₀ := 2*B/t+(n:ℝ)/H
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hRadius : 0 < B+r := add_pos_of_pos_of_nonneg hB₀ hr
  have hHeight : 0 < H*Real.exp (-a*r) := mul_pos hH (Real.exp_pos _)
  obtain ⟨-,hMain⟩ := dyson_fixed_phase_point_log_distance_bound x ht hRadius hHeight
    (hE.trans (le_add_of_nonneg_right hr)) hw hz hwIm hzIm hPhase hOff
  have hL : 0 < L := add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg n) hHeight.le)
  have hL₀ : 0 < L₀ := add_pos_of_pos_of_nonneg (div_pos (by positivity) ht)
    (div_nonneg (Nat.cast_nonneg n) hH.le)
  have hExp : 1 ≤ Real.exp (a*r) := Real.one_le_exp (mul_nonneg ha hr)
  have hRadiusBound : B+r ≤ B*(1+r) := by
    have h := mul_nonneg (sub_nonneg.mpr hB) hr
    nlinarith only [h]
  have hLBound : L ≤ L₀*(1+r)*Real.exp (a*r) := by
    have hFirst := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRadiusBound
      (by norm_num : (0:ℝ) ≤ 2)) ht.le
    have hFirstExp := mul_le_mul_of_nonneg_left hExp (show 0 ≤ (2*B/t)*(1+r) by positivity)
    have hSecond := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 1+r by linarith only [hr])
      (show 0 ≤ (n:ℝ)/H*Real.exp (a*r) by positivity)
    have hRatio : (n:ℝ)/(H*Real.exp (-a*r))=(n:ℝ)/H*Real.exp (a*r) := by
      rw [neg_mul,Real.exp_neg,div_eq_mul_inv,mul_inv,inv_inv];ring
    have hFirst' : 2*(B+r)/t ≤ (2*B/t)*(1+r) := by convert hFirst using 1;ring
    simp only [mul_one,one_mul] at hFirstExp hSecond
    calc
      L = 2*(B+r)/t+(n:ℝ)/H*Real.exp (a*r) := by dsimp only [L];rw [hRatio]
      _ ≤ (2*B/t)*(1+r)*Real.exp (a*r)+(1+r)*((n:ℝ)/H*Real.exp (a*r)) :=
        add_le_add (hFirst'.trans hFirstExp) hSecond
      _ = _ := by dsimp only [L₀];ring
  have hLogL : Real.log L ≤ Real.log L₀+(a+1)*r := by
    have h := Real.log_le_log hL hLBound
    rw [Real.log_mul (mul_ne_zero hL₀.ne' (by positivity : 1+r ≠ 0)) (Real.exp_ne_zero _),
      Real.log_mul hL₀.ne' (by positivity : 1+r ≠ 0),Real.log_exp] at h
    linarith only [h,Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r)]
  have hLogRadius : Real.log (2*(B+r)) ≤ Real.log (2*B)+r := by
    have h := Real.log_le_log (by positivity : 0 < 2*(B+r))
      (mul_le_mul_of_nonneg_left hRadiusBound (by norm_num : (0:ℝ) ≤ 2))
    rw [show 2*(B*(1+r))=(2*B)*(1+r) by ring,
      Real.log_mul (by positivity : 2*B ≠ 0) (by positivity : 1+r ≠ 0)] at h
    linarith only [h,Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r)]
  have hMax : max (Real.log (2*(B+r))) (Real.log L) ≤
      max (Real.log (2*B)) (Real.log L₀)+(a+1)*r := by
    apply max_le
    · have h := le_max_left (Real.log (2*B)) (Real.log L₀)
      have hAR := mul_nonneg ha hr
      linarith only [hLogRadius,h,hAR]
    · exact hLogL.trans (add_le_add_left (le_max_right _ _) _)
  exact hMain.trans (add_le_add_left hMax _)

end
end AggarwalHuang
