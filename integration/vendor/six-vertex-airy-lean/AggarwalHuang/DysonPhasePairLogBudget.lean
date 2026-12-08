import AggarwalHuang.DysonPhasePairLogDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# An integrable logarithmic distance bound in phase coordinates
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem dyson_steep_pair_log_distance_budget {n : ℕ} (x : Fin n → ℝ)
    {t E B H a q r : ℝ} (ht : 0 < t) (hB : 1 ≤ B) (hH : 0 < H)
    (ha : 0 ≤ a) (hE : |E| ≤ B) {w z : ℂ}
    (hw : ‖w‖ ≤ B+(q+r)) (hz : ‖z‖ ≤ B+(q+r))
    (hwIm : H*Real.exp (-a*(q+r)) ≤ w.im)
    (hzIm : H*Real.exp (-a*(q+r)) ≤ z.im) (hqr : 0 < q+r)
    {c : ℂ} (hW : finiteDysonPhase t E x w=c-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=c+(r:ℂ)) :
    |Real.log ‖w-z‖| ≤
      max (Real.log (2*B)) (Real.log (2*B/t+(n:ℝ)/H))+
        (a+1)*(q+r)+|Real.log (q+r)| := by
  let s := q+r
  let L := 2*(B+s)/t+(n:ℝ)/(H*Real.exp (-a*s))
  let L₀ := 2*B/t+(n:ℝ)/H
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hS : 0 < s := hqr
  have hRadius : 0 < B+s := add_pos hB₀ hS
  have hHeight : 0 < H*Real.exp (-a*s) := mul_pos hH (Real.exp_pos _)
  obtain ⟨hDist,hLower,hUpper⟩ := dyson_steep_pair_log_distance_bound x ht hRadius hHeight
    (hE.trans (le_add_of_nonneg_right hS.le)) hw hz hwIm hzIm hqr hW hZ
  have hL : 0 < L := add_pos_of_pos_of_nonneg (by positivity)
    (div_nonneg (Nat.cast_nonneg n) hHeight.le)
  have hL₀ : 0 < L₀ := add_pos_of_pos_of_nonneg (div_pos (by positivity) ht)
    (div_nonneg (Nat.cast_nonneg n) hH.le)
  have hExp : 1 ≤ Real.exp (a*s) := Real.one_le_exp (mul_nonneg ha hS.le)
  have hRadiusBound : B+s ≤ B*(1+s) := by
    have h := mul_nonneg (sub_nonneg.mpr hB) hS.le
    nlinarith only [h]
  have hLBound : L ≤ L₀*(1+s)*Real.exp (a*s) := by
    have hFirst := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRadiusBound
      (by norm_num : (0:ℝ)≤2)) ht.le
    have hFirstExp := mul_le_mul_of_nonneg_left hExp
      (show 0 ≤ (2*B/t)*(1+s) by positivity)
    have hSecond := mul_le_mul_of_nonneg_right (show (1:ℝ)≤1+s by linarith only [hS])
      (show 0 ≤ (n:ℝ)/H*Real.exp (a*s) by positivity)
    have hRatio : (n:ℝ)/(H*Real.exp (-a*s)) = (n:ℝ)/H*Real.exp (a*s) := by
      rw [neg_mul,Real.exp_neg,div_eq_mul_inv,mul_inv,inv_inv]
      ring
    have hFirst' : 2*(B+s)/t ≤ (2*B/t)*(1+s) := by
      convert hFirst using 1 <;> ring
    simp only [mul_one,one_mul] at hFirstExp hSecond
    calc
      L = 2*(B+s)/t+(n:ℝ)/H*Real.exp (a*s) := by dsimp only [L]; rw [hRatio]
      _ ≤ (2*B/t)*(1+s)*Real.exp (a*s)+(1+s)*((n:ℝ)/H*Real.exp (a*s)) :=
        add_le_add (hFirst'.trans hFirstExp) hSecond
      _ = _ := by dsimp only [L₀]; ring
  have hLogL : Real.log L ≤ Real.log L₀+(a+1)*s := by
    have h := Real.log_le_log hL hLBound
    rw [Real.log_mul (mul_ne_zero hL₀.ne' (by positivity : 1+s ≠ 0)) (Real.exp_ne_zero _),
      Real.log_mul hL₀.ne' (by positivity : 1+s ≠ 0),Real.log_exp] at h
    have hLogOne := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+s)
    linarith only [h,hLogOne]
  have hLogRadius : Real.log (2*(B+s)) ≤ Real.log (2*B)+s := by
    have h := Real.log_le_log (by positivity : 0 < 2*(B+s))
      (mul_le_mul_of_nonneg_left hRadiusBound (by norm_num : (0:ℝ)≤2))
    rw [show 2*(B*(1+s))=(2*B)*(1+s) by ring,
      Real.log_mul (by positivity : 2*B ≠ 0) (by positivity : 1+s ≠ 0)] at h
    linarith only [h,Real.log_le_sub_one_of_pos (by positivity : 0 < 1+s)]
  apply abs_le.mpr
  constructor
  · have h := hLower.trans (sub_le_sub_right hLogL (Real.log s))
    have hMax := le_max_right (Real.log (2*B)) (Real.log L₀)
    have hAbs := neg_abs_le (Real.log s)
    change -(max (Real.log (2*B)) (Real.log L₀)+(a+1)*s+|Real.log s|) ≤ Real.log ‖w-z‖
    linarith only [h,hMax,hAbs]
  · have h := hUpper.trans hLogRadius
    have hMax := le_max_left (Real.log (2*B)) (Real.log L₀)
    have hAS := mul_nonneg ha hS.le
    change Real.log ‖w-z‖ ≤ max (Real.log (2*B)) (Real.log L₀)+(a+1)*s+|Real.log s|
    linarith only [h,hMax,hAS,abs_nonneg (Real.log s)]

theorem abs_log_le_phase_cutoff {ε s : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hs : ε ≤ s) :
    |Real.log s| ≤ s-Real.log ε := by
  have hs₀ : 0 < s := hε.trans_le hs
  have hLower := Real.log_le_log hε hs
  have hUpper := Real.log_le_sub_one_of_pos hs₀
  have hεLog := Real.log_nonpos hε.le hε₁
  exact abs_le.mpr ⟨by linarith only [hLower,hs₀],by linarith only [hUpper,hεLog]⟩

theorem dyson_steep_pair_log_distance_budget_of_cutoff {n : ℕ} (x : Fin n → ℝ)
    {t E B H a q r ε : ℝ} (ht : 0 < t) (hB : 1 ≤ B) (hH : 0 < H)
    (ha : 0 ≤ a) (hE : |E| ≤ B) {w z : ℂ}
    (hw : ‖w‖ ≤ B+(q+r)) (hz : ‖z‖ ≤ B+(q+r))
    (hwIm : H*Real.exp (-a*(q+r)) ≤ w.im)
    (hzIm : H*Real.exp (-a*(q+r)) ≤ z.im)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hqr : ε ≤ q+r)
    {c : ℂ} (hW : finiteDysonPhase t E x w=c-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=c+(r:ℂ)) :
    |Real.log ‖w-z‖| ≤
      max (Real.log (2*B)) (Real.log (2*B/t+(n:ℝ)/H))-
        Real.log ε+(a+2)*(q+r) := by
  have h := dyson_steep_pair_log_distance_budget x ht hB hH ha hE hw hz hwIm hzIm
    (hε.trans_le hqr) hW hZ
  have hLog := abs_log_le_phase_cutoff hε hε₁ hqr
  linarith only [h,hLog]

end

end AggarwalHuang
