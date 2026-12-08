import AggarwalHuang.GaussianIntervalMassBound
import AggarwalHuang.DeformedDysonCountCovariance

/-! # Counting a fixed particle array after a common Gaussian shift -/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

theorem integral_gaussian_shifted_interval_indicator {v : ℝ≥0} (hv : v ≠ 0)
    (z : ℝ) {c : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a ≤ b) :
    (∫ r : ℝ, (if z+r/c ∈ Ioc a b then (1:ℝ) else 0) ∂gaussianReal 0 v) ≤
      (b-a)*c*(Real.sqrt (v:ℝ))⁻¹ := by
  have hMem (r : ℝ) : z+r/c ∈ Ioc a b ↔ r ∈ Ioc ((a-z)*c) ((b-z)*c) := by
    simp only [mem_Ioc]
    constructor
    · intro h
      constructor
      · exact (lt_div_iff₀ hc).mp (by linarith only [h.1])
      · exact (div_le_iff₀ hc).mp (by linarith only [h.2])
    · intro h
      constructor
      · have h' := (lt_div_iff₀ hc).mpr h.1
        linarith only [h']
      · have h' := (div_le_iff₀ hc).mpr h.2
        linarith only [h']
  simp_rw [hMem]
  have hInd : (fun r : ℝ => if r ∈ Ioc ((a-z)*c) ((b-z)*c) then (1:ℝ) else 0) =
      (Ioc ((a-z)*c) ((b-z)*c)).indicator (1 : ℝ → ℝ) := by
    ext r
    simp only [indicator_apply,Pi.one_apply]
  rw [hInd,integral_indicator_one measurableSet_Ioc]
  have hBound := gaussianReal_real_Ioc_le_inv_sqrt 0 hv
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hab z) hc.le)
  convert hBound using 1
  ring

theorem integral_gaussian_shifted_particle_count_le {n : ℕ} (z : Fin n → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a ≤ b) :
    (∫ r : ℝ, (dysonCountIn (Ioc a b) (fun i => z i+r/c):ℝ) ∂gaussianReal 0 v) ≤
      (n:ℝ)*(b-a)*c*(Real.sqrt (v:ℝ))⁻¹ := by
  classical
  have hInt (i : Fin n) : Integrable
      (fun r : ℝ => if z i+r/c ∈ Ioc a b then (1:ℝ) else 0) (gaussianReal 0 v) := by
    have hM : Measurable (fun r : ℝ => z i+r/c) := by fun_prop
    exact Integrable.mono' (integrable_const (1:ℝ))
      ((Measurable.ite (hM measurableSet_Ioc) measurable_const measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun r => by split <;> norm_num)
  have hEq (r : ℝ) : (dysonCountIn (Ioc a b) (fun i => z i+r/c):ℝ) =
      ∑ i : Fin n, if z i+r/c ∈ Ioc a b then (1:ℝ) else 0 := by
    simp only [dysonCountIn,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  refine (Finset.sum_le_sum (fun i _ => integral_gaussian_shifted_interval_indicator hv
    (z i) hc hab)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end AggarwalHuang
