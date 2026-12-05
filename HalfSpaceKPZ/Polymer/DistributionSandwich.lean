module

public import HalfSpaceKPZ.Polymer.AlmostSureContinuousMapping
public import HalfSpaceKPZ.Polymer.ArrayApproximation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Distributional comparison for ordered real variables -/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- If two ordered bounds converge in law to the same real limit, a random
variable between them has that limit as well. The variables may be
dependent, and the ordering may hold almost surely in sufficiently large rows. -/
theorem tendstoInDistribution_of_ae_real_sandwich {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : ℕ → Measure Ω}
    [∀ N, IsProbabilityMeasure (μ N)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {L X U : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hL : TendstoInDistribution L atTop Z μ ν) (hU : TendstoInDistribution U atTop Z μ ν)
    (hX : ∀ N, AEMeasurable (X N) (μ N))
    (hOrder : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ N, L N ω ≤ X N ω ∧ X N ω ≤ U N ω) :
    TendstoInDistribution X atTop Z μ ν := by
  have habs (v : ℝ) : |arctan v| ≤ π/2 :=
    abs_le.mpr ⟨(arctan_mem_Ioo v).1.le,(arctan_mem_Ioo v).2.le⟩
  let g : BoundedContinuousFunction ℝ ℝ :=
    ⟨⟨arctan,continuous_arctan⟩,π,fun a b ↦ by
      rw [Real.dist_eq]
      linarith [abs_sub (arctan a) (arctan b),habs a,habs b]⟩
  have hi {ρ : Measure Ω} [IsProbabilityMeasure ρ]
      {V : Ω → ℝ} (hV : AEMeasurable V ρ) : Integrable (arctan ∘ V) ρ := by
    refine (integrable_const (π/2)).mono'
      (continuous_arctan.measurable.comp_aemeasurable hV).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact habs _
  have hMeanL := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hL.forall_aemeasurable hL.aemeasurable_limit).mp hL g
  have hMeanU := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hU.forall_aemeasurable hU.aemeasurable_limit).mp hU g
  change Tendsto (fun N ↦ ∫ ω, arctan (L N ω) ∂μ N) atTop (𝓝 (∫ ω, arctan (Z ω) ∂ν)) at hMeanL
  change Tendsto (fun N ↦ ∫ ω, arctan (U N ω) ∂μ N) atTop (𝓝 (∫ ω, arctan (Z ω) ∂ν)) at hMeanU
  have hMean : Tendsto (fun N ↦ (∫ ω, arctan (U N ω) ∂μ N)-(∫ ω, arctan (L N ω) ∂μ N)) atTop (𝓝 0) := by
    simpa only [sub_self] using hMeanU.sub hMeanL
  have hAtan : TendstoInDistribution (fun N ↦ arctan ∘ X N) atTop (arctan ∘ Z) μ ν := by
    refine tendstoInDistribution_of_meanNorm_approximation
      (fun N ↦ continuous_arctan.measurable.comp_aemeasurable (hX N))
      (continuous_arctan.measurable.comp_aemeasurable hL.aemeasurable_limit) fun ε hε ↦ ?_
    refine ⟨fun N ↦ arctan ∘ L N,arctan ∘ Z,hL.continuous_comp continuous_arctan,?_,?_⟩
    · filter_upwards [hOrder,hMean.eventually_lt_const hε] with N ho hN
      have hiL := hi (hL.forall_aemeasurable N)
      have hiX := hi (hX N)
      have hiU := hi (hU.forall_aemeasurable N)
      refine ⟨(hiX.sub hiL).norm,?_⟩
      calc
        _ ≤ ∫ ω, (arctan (U N ω)-arctan (L N ω)) ∂μ N := by
          apply integral_mono_ae (hiX.sub hiL).norm (hiU.sub hiL)
          filter_upwards [ho] with ω hw
          have hl := arctan_strictMono.monotone hw.1
          have hu := arctan_strictMono.monotone hw.2
          change ‖arctan (X N ω)-arctan (L N ω)‖ ≤ _
          rw [Real.norm_of_nonneg (sub_nonneg.mpr hl)]
          exact sub_le_sub_right hu _
        _ ≤ ε := by
          change (∫ ω, (arctan ∘ U N) ω-(arctan ∘ L N) ω ∂μ N) ≤ ε
          rw [integral_sub hiU hiL]
          exact hN.le
    · simp [hε.le]
  have htan : Measurable tan := by
    rw [show tan = fun x ↦ sin x/cos x from funext tan_eq_sin_div_cos]
    exact continuous_sin.measurable.div continuous_cos.measurable
  have h := tendstoInDistribution_comp_of_ae_continuousAt hAtan htan
    (Eventually.of_forall fun ω ↦ continuousAt_tan.mpr (cos_arctan_pos (Z ω)).ne')
  refine h.congr (fun N ↦ Eventually.of_forall fun ω ↦ tan_arctan (X N ω))
    (Eventually.of_forall fun ω ↦ tan_arctan (Z ω))

end HalfSpaceKPZ.Polymer
