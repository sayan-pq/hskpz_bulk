import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Convergence of probability densities of fixed mass

For nonnegative densities of mass one, pointwise convergence implies
convergence in the integral of the absolute difference. This lets us
extend the bridge marginal identity to every interior time.
-/

namespace AggarwalHuang

open Filter MeasureTheory
open scoped ENNReal Topology

theorem tendsto_integral_abs_sub_of_density {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → X → ℝ} {g : X → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (hfn : ∀ i, 0 ≤ᵐ[μ] f i) (hgn : 0 ≤ᵐ[μ] g)
    (hfm : ∀ i, ∫ x, f i x ∂μ = 1) (hgm : ∫ x, g x ∂μ = 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ x, |f i x-g x| ∂μ) l (𝓝 0) := by
  have hMin (i : ι) : Integrable (fun x => min (f i x) (g x)) μ := by
    refine hg.mono' ((hf i).aemeasurable.min hg.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hfn i,hgn] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  have hM : Tendsto (fun i => ∫ x, min (f i x) (g x) ∂μ) l (𝓝 1) := by
    rw [← hgm]
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun i => (hMin i).aestronglyMeasurable)
      ?_ hg ?_
    · exact Eventually.of_forall fun i => by
        filter_upwards [hfn i,hgn] with x hx hy
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
        exact min_le_right _ _
    · filter_upwards [hlim] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := g x))
  have hFormula (i : ι) : (∫ x, |f i x-g x| ∂μ) =
      2-2*(∫ x, min (f i x) (g x) ∂μ) := by
    have h := integral_sub ((hf i).add hg) ((hMin i).const_mul 2)
    have hEq (x : X) : |f i x-g x| = f i x+g x-2*min (f i x) (g x) := by
      rcases le_total (f i x) (g x) with hl | hl
      · rw [min_eq_left hl, abs_of_nonpos (sub_nonpos.mpr hl)]
        ring
      · rw [min_eq_right hl, abs_of_nonneg (sub_nonneg.mpr hl)]
        ring
    simp_rw [hEq]
    simpa only [Pi.sub_apply, Pi.add_apply, integral_add (hf i) hg,
      integral_const_mul, hfm, hgm, one_add_one_eq_two] using h
  simp_rw [hFormula]
  simpa using (tendsto_const_nhds (x := (2:ℝ))).sub (hM.const_mul 2)

end AggarwalHuang
