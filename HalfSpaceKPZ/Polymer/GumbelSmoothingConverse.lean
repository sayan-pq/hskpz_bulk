module

public import HalfSpaceKPZ.Polymer.GumbelSmoothing
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Gumbel-smoothed evaluations of a continuous weak limit -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Vanishing Gumbel noise leaves the CDF limit unchanged when the weak
limit has a continuous CDF. -/
theorem tendsto_gumbelSmoothedCDF_of_probabilityMeasure_tendsto {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {κ : ι → ℝ}
    (hκ : Tendsto κ l atTop) (hν : Continuous (cdf (ν : Measure ℝ)))
    (hμ : Tendsto μ l (𝓝 ν)) (s : ℝ) :
    Tendsto (fun i ↦ gumbelSmoothedCDF (μ i : Measure ℝ) (κ i) s) l
      (𝓝 (cdf (ν : Measure ℝ) s)) := by
  let F (x : ℝ) := cdf (ν : Measure ℝ) x
  have hCDF (x : ℝ) : Tendsto (fun i ↦ cdf (μ i : Measure ℝ) x) l (𝓝 (F x)) := by
    rw [show (fun i ↦ (cdf (μ i : Measure ℝ)) x) = fun i ↦ (μ i : Measure ℝ).real (Iic x) from
      funext fun i ↦ cdf_eq_real _ _]
    rw [show F x = (ν : Measure ℝ).real (Iic x) from cdf_eq_real _ _]
    have hBd : (ν : Measure ℝ) (frontier (Iic x)) = 0 := by
      rw [frontier_Iic,← measure_cdf (ν : Measure ℝ),StieltjesFunction.measure_singleton,
        (hν.continuousAt (x := x)).continuousWithinAt.leftLim_eq]
      simp
    exact (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) (Iic x))).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hBd)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hν.continuousAt (x := s)) (ε/2) (by positivity)
  let d := δ/2
  have hd : 0 < d := half_pos hδ
  have hnear₁ : dist (F (s-d)) (F s) < ε/2 := hnear (by
    rw [Real.dist_eq,show s-d-s = -d by ring,abs_neg,abs_of_pos hd]; dsimp [d]; linarith)
  have hnear₂ : dist (F (s+d)) (F s) < ε/2 := hnear (by
    rw [Real.dist_eq,show s+d-s = d by ring,abs_of_pos hd]; dsimp [d]; linarith)
  rw [Real.dist_eq,abs_lt] at hnear₁ hnear₂
  have hG : Tendsto (fun i ↦ exp (-exp (κ i*d))) l (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_exp_atTop.comp (hκ.atTop_mul_const hd)))
  have hE : Tendsto (fun i ↦ exp (-κ i*d)) l (𝓝 0) := by
    have h := tendsto_exp_atBot.comp (hκ.atTop_mul_const_of_neg (neg_neg_of_pos hd))
    change Tendsto (fun i ↦ exp (κ i * -d)) l (𝓝 0) at h
    simpa only [mul_neg,neg_mul] using h
  have hD : Tendsto (fun i ↦ exp (-exp (-κ i*d))) l (𝓝 1) := by
    have h := continuous_exp.continuousAt.tendsto.comp hE.neg
    change Tendsto (fun i ↦ exp (-exp (-κ i*d))) l (𝓝 (exp (-0))) at h
    simpa only [neg_zero,exp_zero] using h
  have hLo : Tendsto (fun i ↦ cdf (μ i : Measure ℝ) (s-d)*exp (-exp (-κ i*d))) l
      (𝓝 (F (s-d))) := by simpa only [mul_one] using (hCDF (s-d)).mul hD
  have hHi : Tendsto (fun i ↦ cdf (μ i : Measure ℝ) (s+d) +
      (1-cdf (μ i : Measure ℝ) (s+d))*exp (-exp (κ i*d))) l
      (𝓝 (F (s+d))) := by
    simpa only [mul_zero,add_zero] using (hCDF (s+d)).add
      ((tendsto_const_nhds.sub (hCDF (s+d))).mul hG)
  filter_upwards [hκ.eventually_ge_atTop 0,hLo.eventually_const_lt (show F s-ε < F (s-d) by linarith [hnear₁.1]),
    hHi.eventually_lt_const (show F (s+d) < F s+ε by linarith [hnear₂.2])] with i hi hlo hhi
  have hLower := (le_div_iff₀ (exp_pos _)).mp (cdf_upper_of_gumbel (μ i : Measure ℝ) (s := s-d) (δ := d) hi)
  have hUpper := (le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (exp_pos _))))).mp
    (one_sub_cdf_upper_of_gumbel (μ i : Measure ℝ) (s := s+d) (δ := d) hi)
  rw [sub_add_cancel] at hLower
  rw [add_sub_cancel_right] at hUpper
  rw [Real.dist_eq,abs_lt]
  change -ε < gumbelSmoothedCDF (μ i : Measure ℝ) (κ i) s-F s ∧
    gumbelSmoothedCDF (μ i : Measure ℝ) (κ i) s-F s < ε
  constructor <;> linarith only [hlo,hLower,hhi,hUpper]

end HalfSpaceKPZ.Polymer
