import AggarwalHuang.ExponentialCutWeightedGrowth

/-! # The true cut growth leaves a half-speed exponential weight -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000

theorem exp_neg_mul_normalized_cut_le_half_decay
    {δ C Lδ L s : ℝ} (hδ : 0 < δ) (hLδ : 0 ≤ Lδ) (hL : 0 ≤ L) (hs : 0 ≤ s)
    {w v z : ℂ} (hGauge : Real.exp C*Real.exp (δ*z.re) ≤ 3)
    (hWZ : w ≠ z) (hWZStar : w ≠ conj z) (hVZ : v ≠ z) (hVZStar : v ≠ conj z)
    (hNw : δ*‖w-z‖ ≤ 1+s/4) (hNwStar : δ*‖w-conj z‖ ≤ 1+s/4)
    (hNv : δ*‖v-z‖ ≤ 1+s/4) (hNvStar : δ*‖v-conj z‖ ≤ 1+s/4)
    (hLogδ : |Real.log δ| ≤ Lδ)
    (hLogw : |Real.log ‖w-z‖| ≤ L) (hLogwStar : |Real.log ‖w-conj z‖| ≤ L)
    (hLogv : |Real.log ‖v-z‖| ≤ L) (hLogvStar : |Real.log ‖v-conj z‖| ≤ L) :
    Real.exp (-s)*Real.exp C*‖exponentialArmLogCut δ w v z‖ ≤
      12*Real.exp 2*Real.exp (-s/2)*(Lδ+L+Real.pi+1+s/4) := by
  have hK : 0 ≤ 1+s/4 := by linarith only [hs]
  have h := mul_le_mul_of_nonneg_left
    (exp_mul_norm_exponentialArmLogCut_le_global hδ hK hLδ hL hGauge hWZ hWZStar hVZ hVZStar
      hNw hNwStar hNv hNvStar hLogδ hLogw hLogwStar hLogv hLogvStar) (Real.exp_nonneg (-s))
  have hExp : Real.exp (-s)*Real.exp (2*(1+s/4))=Real.exp 2*Real.exp (-s/2) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (-s)*(12*Real.exp (2*(1+s/4))*(Lδ+L+Real.pi+(1+s/4))) := by
      simpa only [mul_assoc] using h
    _ = 12*(Real.exp (-s)*Real.exp (2*(1+s/4)))*(Lδ+L+Real.pi+1+s/4) := by ring
    _ = _ := by rw [hExp];ring

end
end AggarwalHuang
