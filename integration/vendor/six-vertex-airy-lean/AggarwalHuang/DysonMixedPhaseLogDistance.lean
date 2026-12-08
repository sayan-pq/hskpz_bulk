import AggarwalHuang.DysonPhasePairSourceLogBudget
import AggarwalHuang.DysonMixedObservationPhaseGap

/-! # Logarithmic pole separation from a quantitative phase gap -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem dyson_pair_log_distance_bound_of_phase_gap {n : ℕ} (x : Fin n → ℝ)
    {t E R h q r : ℝ} (ht : 0 < t) (hR : 0 < R) (hh : 0 < h) (hE : |E| ≤ R)
    {w z : ℂ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hwIm : h ≤ w.im) (hzIm : h ≤ z.im) (hqr : 0 < q+r)
    (hGap : (q+r)/2 ≤ ‖finiteDysonPhase t E x w-finiteDysonPhase t E x z‖) :
    0 < ‖w-z‖ ∧
      -Real.log ‖w-z‖ ≤ Real.log (2*R/t+(n:ℝ)/h)-Real.log (q+r)+Real.log 2 ∧
      Real.log ‖w-z‖ ≤ Real.log (2*R) := by
  have hL : 0 < 2*R/t+(n:ℝ)/h :=
    add_pos_of_pos_of_nonneg (div_pos (mul_pos (by norm_num) hR) ht)
      (div_nonneg (Nat.cast_nonneg n) hh.le)
  have hDiff := hGap.trans (norm_finiteDysonPhase_sub_le_on_upper_ball x ht hh hE hw hz hwIm hzIm)
  have hDist : 0 < ‖w-z‖ := by
    by_contra! hZero
    have hZero' := le_antisymm hZero (norm_nonneg (w-z))
    rw [hZero',mul_zero] at hDiff
    linarith only [hDiff,hqr]
  have hLog := Real.log_le_log (half_pos hqr) hDiff
  rw [Real.log_div hqr.ne' (by norm_num : (2:ℝ)≠0),Real.log_mul hL.ne' hDist.ne'] at hLog
  have hNorm : ‖w-z‖ ≤ 2*R := (norm_sub_le w z).trans (by linarith only [hw,hz])
  exact ⟨hDist,by linarith only [hLog],Real.log_le_log hDist hNorm⟩

theorem dyson_pair_log_distance_budget_of_phase_gap {n : ℕ} (x : Fin n → ℝ)
    {t E B H a q r : ℝ} (ht : 0 < t) (hB : 1 ≤ B) (hH : 0 < H)
    (ha : 0 ≤ a) (hE : |E| ≤ B) {w z : ℂ}
    (hw : ‖w‖ ≤ B+(q+r)) (hz : ‖z‖ ≤ B+(q+r))
    (hwIm : H*Real.exp (-a*(q+r)) ≤ w.im)
    (hzIm : H*Real.exp (-a*(q+r)) ≤ z.im) (hqr : 0 < q+r)
    (hGap : (q+r)/2 ≤ ‖finiteDysonPhase t E x w-finiteDysonPhase t E x z‖) :
    |Real.log ‖w-z‖| ≤
      max (Real.log (2*B)) (Real.log (2*B/t+(n:ℝ)/H))+Real.log 2+
        (a+1)*(q+r)+|Real.log (q+r)| := by
  let s := q+r
  let L := 2*(B+s)/t+(n:ℝ)/(H*Real.exp (-a*s))
  let L₀ := 2*B/t+(n:ℝ)/H
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hS : 0 < s := hqr
  have hRadius : 0 < B+s := add_pos hB₀ hS
  have hHeight : 0 < H*Real.exp (-a*s) := mul_pos hH (Real.exp_pos _)
  obtain ⟨hDist,hLower,hUpper⟩ := dyson_pair_log_distance_bound_of_phase_gap x ht hRadius hHeight
    (hE.trans (le_add_of_nonneg_right hS.le)) hw hz hwIm hzIm hqr hGap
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
      convert hFirst using 1
      ring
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
  · have h := hLower.trans (add_le_add_left (sub_le_sub_right hLogL (Real.log s)) (Real.log 2))
    have hMax := le_max_right (Real.log (2*B)) (Real.log L₀)
    have hAbs := neg_abs_le (Real.log s)
    change -(max (Real.log (2*B)) (Real.log L₀)+Real.log 2+(a+1)*s+|Real.log s|) ≤ Real.log ‖w-z‖
    linarith only [h,hMax,hAbs]
  · have h := hUpper.trans hLogRadius
    have hMax := le_max_left (Real.log (2*B)) (Real.log L₀)
    have hAS := mul_nonneg ha hS.le
    change Real.log ‖w-z‖ ≤ max (Real.log (2*B)) (Real.log L₀)+Real.log 2+(a+1)*s+|Real.log s|
    linarith only [h,hMax,hAS,abs_nonneg (Real.log s),Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem dyson_pair_log_distance_cutoff_budget_of_phase_gap {n : ℕ} (x : Fin n → ℝ)
    {t E B H a q r ε : ℝ} (ht : 0 < t) (hB : 1 ≤ B) (hH : 0 < H)
    (ha : 0 ≤ a) (hE : |E| ≤ B) {w z : ℂ}
    (hw : ‖w‖ ≤ B+(q+r)) (hz : ‖z‖ ≤ B+(q+r))
    (hwIm : H*Real.exp (-a*(q+r)) ≤ w.im)
    (hzIm : H*Real.exp (-a*(q+r)) ≤ z.im)
    (hε : 0 < ε) (hεOne : ε ≤ 1) (hCut : ε ≤ q+r)
    (hGap : (q+r)/2 ≤ ‖finiteDysonPhase t E x w-finiteDysonPhase t E x z‖) :
    |Real.log ‖w-z‖| ≤ max (Real.log (2*B)) (Real.log (2*B/t+(n:ℝ)/H))+
      Real.log 2-Real.log ε+(a+2)*(q+r) := by
  have h := dyson_pair_log_distance_budget_of_phase_gap x ht hB hH ha hE
    hw hz hwIm hzIm (hε.trans_le hCut) hGap
  have hLog := abs_log_le_phase_cutoff hε hεOne hCut
  nlinarith only [h,hLog]

theorem dyson_mixed_steep_pair_log_ratio_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t P a b B H q r ε σ : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hN : criticalCount m ≤ P)
    (hInv : t⁻¹ ≤ P) (hShift : |a-b| ≤ 1) (hB : 1 ≤ B) (hA : |a| ≤ B) (hBobs : |b| ≤ B)
    (hH : 0 < H) (hε : 0 < ε) (hεOne : ε ≤ 1) (hCut : ε ≤ q+r)
    (hSmall : |a-b| * P*(3+2*B) ≤ ε/4) (hσ : |σ|=1)
    {w z : ℂ} (hw : ‖w‖ ≤ B+(q+r)) (hz : ‖z‖ ≤ B+(q+r))
    (hwIm : H*Real.exp (-4*(q+r)) ≤ w.im)
    (hzIm : H*Real.exp (-4*(q+r)) ≤ z.im)
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+((σ*q:ℝ):ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-((σ*r:ℝ):ℂ)) :
    0 < ‖w-z‖ ∧ 0 < ‖w-star z‖ ∧
      |Real.log (‖w-star z‖/‖w-z‖)| ≤
        max (Real.log (2*B)) (Real.log (2*B/t+((m+1:ℕ):ℝ)/H))+
        max (Real.log (2*B)) (-Real.log H)+Real.log 2-Real.log ε+11*(q+r) := by
  have hs : 0 < q+r := hε.trans_le hCut
  have hHeight : 0 < H*Real.exp (-4*(q+r)) := mul_pos hH (Real.exp_pos _)
  have hGap := dyson_mixed_steep_phase_gap x ht hP hN hInv hShift hB hA hBobs
    hε hεOne hCut hSmall hσ hz hW hZ
  have hSame := dyson_pair_log_distance_cutoff_budget_of_phase_gap x ht hB hH
    (by norm_num : (0:ℝ) ≤ 4) hA hw hz hwIm hzIm hε hεOne hCut hGap
  have hCross := dyson_cross_pair_log_distance_budget hB hH (by norm_num : (0:ℝ) ≤ 4)
    hs.le hw hz hwIm ((hHeight.trans_le hzIm).le)
  have hSamePos : 0 < ‖w-z‖ := by
    have h := dyson_pair_log_distance_bound_of_phase_gap x ht
      (by linarith only [hB,hs] : 0 < B+(q+r)) hHeight
      (hA.trans (le_add_of_nonneg_right hs.le)) hw hz hwIm hzIm hs hGap
    exact h.1
  refine ⟨hSamePos,hCross.1,?_⟩
  rw [Real.log_div hCross.1.ne' hSamePos.ne']
  have hTriangle := abs_sub (Real.log ‖w-star z‖) (Real.log ‖w-z‖)
  nlinarith only [hTriangle,hCross.2,hSame]

end
end AggarwalHuang
