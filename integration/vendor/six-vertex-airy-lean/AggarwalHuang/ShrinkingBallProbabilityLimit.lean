import AHMeasureCompat
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# A probability law confined to a shrinking ball converges to a point mass
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem tendsto_probabilityMeasure_dirac_of_ae_dist_lt {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (R : ℕ → ProbabilityMeasure X) (x : X) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (hBall : ∀ j, ∀ᵐ y ∂(R j : Measure X), dist y x < r j) :
    Tendsto R atTop (𝓝 (diracProba x)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hDirac : (∫ y, f y ∂(diracProba x : Measure X))=f x := by simp [diracProba]
  rw [hDirac]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hBound⟩ := (Metric.continuousAt_iff.mp (f.continuous.continuousAt (x:=x)))
    (ε/2) (by positivity)
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with j hj
  have hNorm : ∀ᵐ y ∂(R j : Measure X), ‖f y-f x‖ ≤ ε/2 := by
    filter_upwards [hBall j] with y hy
    have h := hBound ((hy.trans hj))
    simpa only [dist_eq_norm] using h.le
  have hIntegral := norm_integral_le_of_norm_le_const hNorm
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] at hIntegral
  have hEq : (∫ y, f y-f x ∂(R j : Measure X))=(∫ y, f y ∂(R j : Measure X))-f x := by
    rw [integral_sub (f.integrable _) (integrable_const _),integral_const]
    simp only [measureReal_univ_eq_one,one_smul]
  rw [dist_eq_norm,←hEq]
  exact hIntegral.trans_lt (half_lt_self hε)

end
end AggarwalHuang
