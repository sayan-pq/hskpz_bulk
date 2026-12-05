module

public import HalfSpaceKPZ.Polymer.ExceptionalRowTail
import HalfSpaceKPZ.Probability.SHEContinuousComposition

/-! # Identification of the exceptional-row limit with the canonical superposition -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Any jointly measurable full-space version gives the canonical
half-Brownian integral on the independent Brownian and noise space. -/
theorem ae_brownianSHESuperposition_full_eq_integral (α : ℝ) {t y : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion fullSHEKernelBound (univ : Set ℝ))
    (mR : Measurable (Function.uncurry R.kernel)) :
    ⇑(brownianSHESuperposition fullSHEKernelBound α 0 t y ht) =ᵐ[brownianNoiseLaw] fun z ↦
      ∫ x in Ioi (0 : ℝ), brownianInitialWeight α x.toNNReal z.1 *
        R.kernel ⟨((x,0),(y,t)),trivial,trivial,ht⟩ z.2 := by
  let e (x : ℝ) : SHEEndpointDomain (univ : Set ℝ) := ⟨((x,0),(y,t)),trivial,trivial,ht⟩
  let V (x : ℝ) (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) :=
    brownianInitialWeight α x.toNNReal z.1 * R.kernel (e x) z.2
  have me : Measurable e :=
    (measurable_id.prodMk measurable_const |>.prodMk measurable_const).subtype_mk
  have mV : Measurable (Function.uncurry V) :=
    ((measurable_brownianInitialWeight α).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd.fst)).mul
      (mR.comp ((me.comp measurable_fst).prodMk measurable_snd.snd))
  have hEq (x : ℝ) : V x =ᵐ[brownianNoiseLaw]
      ⇑(brownianSHEIntegrand fullSHEKernelBound α 0 t y ht x) := by
    let f := brownianInitialL2 α x.toNNReal
    let g := fullSHEKernel 0 x t y ht
    have hg : (fun ω ↦ g ω) =ᵐ[whiteNoiseLaw] R.kernel (e x) := R.ae_eq (e x)
    have hf : (fun w ↦ f w) =ᵐ[brownianPathLaw] brownianInitialWeight α x.toNNReal :=
      coeFn_brownianInitialL2 α x.toNNReal
    filter_upwards [coeFn_l2Tensor f g, Measure.quasiMeasurePreserving_fst.ae_eq_comp hf,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hg] with z htens hz₁ hz₂
    change V x z = l2Tensor f g z
    rw [htens]
    exact congrArg₂ (· * ·) hz₁.symm hz₂.symm
  have hcanon := coeFn_integral_L2_eq_integral_pointwise mV hEq
    (integrableOn_brownianSHEIntegrand fullSHEKernelBound α 0 t y ht)
  exact hcanon

/-- The exceptional-row rectangle converges to the canonical half-Brownian
full-space SHE superposition. -/
theorem tendstoInDistribution_exceptionalRow_partition_brownianSHE
    (α : ℝ) {t y : ℝ} (ht : 0 < t) (q : ℕ → EvenSite)
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 (y,t))) :
    TendstoInDistribution
      (fun (N : ℕ) (z : (ℕ → ℝ) × Environment) ↦
        scaledSitePartition (sqrt (N : ℝ))
          (replaceRowWeights (bulkWeight z.2) (fun i ↦ z.1 i.toNat) 0) (0,0) (q N) /
          sqrt (N : ℝ)) atTop
      (⇑(brownianSHESuperposition fullSHEKernelBound α 0 t y ht))
      (fun N ↦ (exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))) brownianNoiseLaw := by
  obtain ⟨R₀⟩ := nonempty_continuousSHEVersion_full
  obtain ⟨R,mR,cR,_⟩ := R₀.exists_jointlyMeasurable
  have hcanon := ae_brownianSHESuperposition_full_eq_integral α (y := y) ht R mR
  refine (tendstoInDistribution_exceptionalRow_partition α ht q hq R mR
    (Eventually.of_forall cR)).congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [hcanon] with z hz
  rw [hz]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
  simp only [Real.coe_toNNReal _ (le_of_lt hx)]

end HalfSpaceKPZ.Polymer
