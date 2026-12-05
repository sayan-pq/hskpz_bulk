module

public import HalfSpaceKPZ.Polymer.AiryCrossover
public import HalfSpaceKPZ.Polymer.AiryTracyWidom
public import HalfSpaceKPZ.Polymer.GumbelSmoothing
public import HalfSpaceKPZ.Polymer.AvoidingPhaseLimit

/-! # The one-point full-space limit from the Airy Laplace law -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The exact finite-time Laplace law needed for the full-space one-point
limit, in the spatial normalization of the Airy kernel. -/
@[expose] def FullSHEAiryCrossoverLaw (F : ContinuousSHEVersion fullSHEKernelBound univ) : Prop :=
  ∀ (t : ℝ) (ht : 0 < t) (s : ℝ),
    let κ := (t/2)^(1/3:ℝ)
    4 ≤ κ →
      (∫ ω, exp (-(exp (t/24-κ*s)*F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω)) ∂whiteNoiseLaw) =
      gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ)

/-- The centered full-space height at the origin in the GUE scaling. -/
@[expose] noncomputable def fullSHEOriginAiryScale (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (t : ℝ) (ht : 0 < t) (ω : NoiseTests → ℝ) : ℝ :=
  (log (F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω)+t/24)/(t/2)^(1/3:ℝ)

theorem measurable_fullSHEOriginAiryScale (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (t : ℝ) (ht : 0 < t) :
    Measurable (fullSHEOriginAiryScale F t ht) :=
  ((measurable_log.comp (mF.comp (measurable_const.prodMk measurable_id))).add_const _).div_const _

/-- In the actual positive full-space SHE, the finite-time Laplace identity
is the Gumbel-smoothed distribution of the centered Airy-scaled height. -/
theorem gumbelSmoothedCDF_fullSHEOriginAiryScale_eq
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (t : ℝ) (ht : 0 < t) (s : ℝ) (hκ : 4 ≤ (t/2)^(1/3:ℝ)) :
    gumbelSmoothedCDF (whiteNoiseLaw.map (fullSHEOriginAiryScale F t ht)) ((t/2)^(1/3:ℝ)) s =
      gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel ((t/2)^(1/3:ℝ))) := by
  let κ := (t/2)^(1/3:ℝ)
  let e : SHEEndpointDomain univ := ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  have hκ₀ : 0 < κ := rpow_pos_of_pos (half_pos ht) _
  rw [← hLaw t ht s hκ]
  unfold gumbelSmoothedCDF
  rw [integral_map (measurable_fullSHEOriginAiryScale F mF t ht).aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [F.ae_pos_full] with ω hPos
  have hZ : 0 < F.kernel e ω := hPos _
  change exp (-exp (κ*(fullSHEOriginAiryScale F t ht ω-s))) = exp (-(exp (t/24-κ*s)*F.kernel e ω))
  rw [show κ*(fullSHEOriginAiryScale F t ht ω-s) = (t/24-κ*s)+log (F.kernel e ω) by
    change κ*((log (F.kernel e ω)+t/24)/κ-s) = _
    field_simp [hκ₀.ne']
    ring, exp_add,exp_log hZ]

/-- The exact full-space narrow-wedge limit conditional on the finite-time
Laplace identity. This includes the factor `2^(-1/3)` from the paper's
height scale. -/
theorem tendstoInDistribution_fullSHE_origin_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (t : ι → ℝ)
    (ht₀ : ∀ i, 0 < t i) (ht : Tendsto t l atTop) :
    TendstoInDistribution (fun i ω ↦
      (log (F.kernel ⟨((0,0),(0,t i)),mem_univ _,mem_univ _,ht₀ i⟩ ω)+t i/24)/(t i)^(1/3:ℝ))
      l (fun z : ℝ ↦ z/(2:ℝ)^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  let κ (i : ι) := (t i/2)^(1/3:ℝ)
  let X (i : ι) := fullSHEOriginAiryScale F (t i) (ht₀ i)
  have hκ : Tendsto κ l atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp
    (ht.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have mX (i : ι) : Measurable (X i) := measurable_fullSHEOriginAiryScale F mF (t i) (ht₀ i)
  let μ (i : ι) := (whiteNoiseLaw.map (X i)).toProbabilityMeasure
  let ν := gueTracyWidomMeasure.toProbabilityMeasure
  have hν : Continuous (cdf (ν : Measure ℝ)) := by
    change Continuous (cdf gueTracyWidomMeasure : ℝ → ℝ)
    rw [show (cdf gueTracyWidomMeasure : ℝ → ℝ) = airyFredholmFunction from funext cdf_gueTracyWidomMeasure]
    exact continuous_airyFredholmFunction
  have hG (s : ℝ) : Tendsto (fun i ↦ gumbelSmoothedCDF (μ i : Measure ℝ) (κ i) s) l
      (𝓝 (cdf (ν : Measure ℝ) s)) := by
    change Tendsto (fun i ↦ gumbelSmoothedCDF (whiteNoiseLaw.map (X i)) (κ i) s) l
      (𝓝 (cdf gueTracyWidomMeasure s))
    rw [cdf_gueTracyWidomMeasure]
    apply ((tendsto_airyCrossoverFredholm s).comp hκ).congr'
    filter_upwards [hκ.eventually_ge_atTop (4:ℝ)] with i hi
    exact (gumbelSmoothedCDF_fullSHEOriginAiryScale_eq F mF hLaw (t i) (ht₀ i) s hi).symm
  have hX : TendstoInDistribution X l id (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
    refine ⟨fun i ↦ (mX i).aemeasurable,measurable_id.aemeasurable,?_⟩
    simpa only [Measure.map_id] using tendsto_probabilityMeasure_of_gumbelSmoothedCDF hκ hν hG
  have hc : Continuous (fun z : ℝ ↦ z/(2:ℝ)^(1/3:ℝ)) := by fun_prop
  have hNorm := hX.continuous_comp hc
  refine hNorm.congr (fun i ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [Function.comp_apply,X,fullSHEOriginAiryScale,div_rpow (ht₀ i).le (by norm_num : (0:ℝ) ≤ 2),← div_mul_eq_div_div,
    div_mul_cancel₀ _ (rpow_pos_of_pos two_pos _).ne']

end HalfSpaceKPZ.Polymer
