import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# A fixed real quantity bounded by a core and two vanishing caps
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

theorem abs_constant_le_core_of_vanishing_caps {A B C : ℝ → ℂ} {d κ K : ℝ}
    (hκ : 0 ≤ κ) (hA : Tendsto A atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0))
    (hCore : ∀ r,|(C r).re| ≤ K) (hEq : ∀ r,d=κ*(A r+C r-B r).re) :
    |d| ≤ κ*K := by
  have hAbsA : Tendsto (fun r => |(A r).re|) atTop (𝓝 0) := by
    simpa only [Complex.zero_re,abs_zero] using! ((Complex.continuous_re.tendsto (0:ℂ)).comp hA).abs
  have hAbsB : Tendsto (fun r => |(B r).re|) atTop (𝓝 0) := by
    simpa only [Complex.zero_re,abs_zero] using! ((Complex.continuous_re.tendsto (0:ℂ)).comp hB).abs
  have hLimit : Tendsto (fun r => κ*(|(A r).re|+K+|(B r).re|)) atTop (𝓝 (κ*K)) := by
    simpa only [zero_add,add_zero] using ((hAbsA.add tendsto_const_nhds).add hAbsB).const_mul κ
  apply ge_of_tendsto hLimit
  exact Eventually.of_forall fun r => by
    have hTriangle := (abs_sub ((A r).re+(C r).re) (B r).re).trans
      (add_le_add_left (abs_add_le (A r).re (C r).re) |(B r).re|)
    have hSum : |(A r+C r-B r).re| ≤ |(A r).re|+K+|(B r).re| := by
      simp only [Complex.add_re,Complex.sub_re]
      linarith only [hTriangle,hCore r]
    rw [hEq r,abs_mul,abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left hSum hκ

end AggarwalHuang
