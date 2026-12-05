module

public import HalfSpaceKPZ.Polymer.Quantile
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak convergence from cumulative probabilities on the real line -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Pointwise CDF convergence implies weak convergence on the line. It
suffices to have convergence at all rational thresholds. -/
theorem tendsto_probabilityMeasure_of_cdf_rat {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : ∀ q : ℚ, Tendsto (fun i ↦ cdf (μ i : Measure ℝ) q) l (𝓝 (cdf (ν : Measure ℝ) q))) :
    Tendsto μ l (𝓝 ν) := by
  have hQ : ∀ᵐ u ∂unitUniform, Tendsto (fun i ↦ quantile (μ i : Measure ℝ) u) l
      (𝓝 (quantile (ν : Measure ℝ) u)) := by
    filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ unitUniform_ae_ne (cdf (ν : Measure ℝ) q)] with u hu
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let v := quantile (ν : Measure ℝ) u
    obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn (show v-ε < v by linarith)
    obtain ⟨s,hs₁,hs₂⟩ := exists_rat_btwn (show v < v+ε by linarith)
    have hr : cdf (ν : Measure ℝ) r < (u:ℝ) := lt_of_not_ge fun hr ↦
      (not_le_of_gt hr₂) ((quantile_le_iff _ _ _).mpr hr)
    have hs : (u:ℝ) < cdf (ν : Measure ℝ) s :=
      lt_of_le_of_ne ((quantile_le_iff _ _ _).mp hs₁.le) (hu s)
    filter_upwards [(h r).eventually_lt_const hr,(h s).eventually_const_lt hs] with i hir his
    have hlo : (r:ℝ) < quantile (μ i : Measure ℝ) u := lt_of_not_ge fun hr ↦
      (not_le_of_gt hir) ((quantile_le_iff _ _ _).mp hr)
    have hhi : quantile (μ i : Measure ℝ) u ≤ (s:ℝ) := (quantile_le_iff _ _ _).mpr his.le
    rw [Real.dist_eq,abs_lt]
    change -ε < quantile (μ i : Measure ℝ) u-v ∧ quantile (μ i : Measure ℝ) u-v < ε
    constructor <;> linarith
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have he (m : ProbabilityMeasure ℝ) : (∫ x, f x ∂(m : Measure ℝ)) =
      ∫ u, f (quantile (m : Measure ℝ) u) ∂unitUniform := by
    rw [← integral_map (measurable_quantile (m : Measure ℝ)).aemeasurable f.continuous.aestronglyMeasurable,
      map_quantile]
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
  · exact Eventually.of_forall fun i ↦ (f.continuous.measurable.comp (measurable_quantile _)).aestronglyMeasurable
  · exact Eventually.of_forall fun i ↦ ae_of_all _ fun u ↦ f.norm_coe_le_norm _
  · exact integrable_const _
  · exact hQ.mono fun u hu ↦ f.continuous.continuousAt.tendsto.comp hu

end HalfSpaceKPZ.Polymer
