import AggarwalHuang.ExponentialLogGlobalBound

/-! # Weighted global growth of the signed exponential cut -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem exp_mul_norm_exponentialArmLogCut_le_global
    {δ K C Lδ L : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hLδ : 0 ≤ Lδ) (hL : 0 ≤ L)
    {w v z : ℂ} (hGauge : Real.exp C*Real.exp (δ*z.re) ≤ 3)
    (hWZ : w ≠ z) (hWZStar : w ≠ conj z) (hVZ : v ≠ z) (hVZStar : v ≠ conj z)
    (hNw : δ*‖w-z‖ ≤ K) (hNwStar : δ*‖w-conj z‖ ≤ K)
    (hNv : δ*‖v-z‖ ≤ K) (hNvStar : δ*‖v-conj z‖ ≤ K)
    (hLogδ : |Real.log δ| ≤ Lδ)
    (hLogw : |Real.log ‖w-z‖| ≤ L) (hLogwStar : |Real.log ‖w-conj z‖| ≤ L)
    (hLogv : |Real.log ‖v-z‖| ≤ L) (hLogvStar : |Real.log ‖v-conj z‖| ≤ L) :
    Real.exp C*‖exponentialArmLogCut δ w v z‖ ≤
      12*Real.exp (2*K)*(Lδ+L+Real.pi+K) := by
  have hRe (a : ℂ) (ha : δ*‖a-z‖ ≤ K) : |δ*(a.re-z.re)| ≤ K := by
    have h := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (a-z)) hδ.le
    simpa only [Complex.sub_re,abs_mul,abs_of_pos hδ] using h.trans ha
  have hEW := hRe w hNw
  have hEV := hRe v hNv
  have hGlobal := norm_exponentialArmLogCut_le_global hδ hK
    (abs_le.mp hEW).1 (abs_le.mp hEV).1 hWZ hWZStar hVZ hVZStar
  let B := 2*(Lδ+L+Real.pi)+2*Real.exp K*K
  have hB0 : 0 ≤ B := by dsimp only [B];positivity
  have hBw : 2*|Real.log δ|+|Real.log ‖w-z‖|+|Real.log ‖w-conj z‖|+2*Real.pi+
      Real.exp K*δ*(‖w-z‖+‖w-conj z‖) ≤ B := by
    have hNs := mul_le_mul_of_nonneg_left (add_le_add hNw hNwStar) (Real.exp_nonneg K)
    dsimp only [B]
    nlinarith only [hLogδ,hLogw,hLogwStar,hNs]
  have hBv : 2*|Real.log δ|+|Real.log ‖v-z‖|+|Real.log ‖v-conj z‖|+2*Real.pi+
      Real.exp K*δ*(‖v-z‖+‖v-conj z‖) ≤ B := by
    have hNs := mul_le_mul_of_nonneg_left (add_le_add hNv hNvStar) (Real.exp_nonneg K)
    dsimp only [B]
    nlinarith only [hLogδ,hLogv,hLogvStar,hNs]
  have hCut : ‖exponentialArmLogCut δ w v z‖ ≤
      (Real.exp (δ*w.re)+Real.exp (δ*v.re))*B := by
    exact hGlobal.trans ((add_le_add (mul_le_mul_of_nonneg_left hBw (Real.exp_nonneg _))
      (mul_le_mul_of_nonneg_left hBv (Real.exp_nonneg _))).trans_eq (by ring))
  have hExp (a : ℂ) (ha : |δ*(a.re-z.re)| ≤ K) :
      Real.exp C*Real.exp (δ*a.re) ≤ 3*Real.exp K := by
    have hEq : Real.exp C*Real.exp (δ*a.re)=
        (Real.exp C*Real.exp (δ*z.re))*Real.exp (δ*(a.re-z.re)) := by
      simp only [←Real.exp_add]
      congr 1
      ring
    rw [hEq]
    exact mul_le_mul hGauge (Real.exp_le_exp.mpr (abs_le.mp ha).2)
      (Real.exp_nonneg _) (by norm_num)
  have hExpSum : Real.exp C*(Real.exp (δ*w.re)+Real.exp (δ*v.re)) ≤ 6*Real.exp K := by
    have h₁ := hExp w hEW
    have h₂ := hExp v hEV
    nlinarith only [h₁,h₂]
  have hEB : B ≤ 2*Real.exp K*(Lδ+L+Real.pi+K) := by
    have hOne := mul_le_mul_of_nonneg_right (Real.one_le_exp hK)
      (by positivity : 0 ≤ 2*(Lδ+L+Real.pi))
    dsimp only [B]
    nlinarith only [hOne]
  calc
    _ ≤ Real.exp C*((Real.exp (δ*w.re)+Real.exp (δ*v.re))*B) :=
      mul_le_mul_of_nonneg_left hCut (Real.exp_nonneg C)
    _ = (Real.exp C*(Real.exp (δ*w.re)+Real.exp (δ*v.re)))*B := by ring
    _ ≤ (6*Real.exp K)*B := mul_le_mul_of_nonneg_right hExpSum hB0
    _ ≤ (6*Real.exp K)*(2*Real.exp K*(Lδ+L+Real.pi+K)) :=
      mul_le_mul_of_nonneg_left hEB (by positivity)
    _ = _ := by rw [show 2*K=K+K by ring,Real.exp_add];ring

end
end AggarwalHuang
