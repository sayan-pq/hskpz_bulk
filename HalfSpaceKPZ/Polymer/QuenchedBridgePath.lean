module

public import HalfSpaceKPZ.Polymer.QuenchedBridgeFinite
public import HalfSpaceKPZ.Probability.BridgeContinuous
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Polymer bridge path measures

Projective extension gives a measurable probability kernel on coordinate
paths. Its partition-weighted average is the deterministic bridge law. -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

private theorem measurable_quenchedBridgeFiniteLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel))
    {I : Type*} [LinearOrder I] (a b : SpaceTime) (time : I → ℝ) (J : Finset I) :
    Measurable (fun ω ↦ inhomogeneousBridgeFiniteLaw (quenchedSpaceTimeKernel Z ω) a b time J) :=
  (Measure.measurable_map _ (inhomogeneousBridgeCoordinates J).measurable).comp
    (measurable_quenchedBridgeSkeletonLaw Z hZ a b (fun j ↦ time (J.orderIsoOfFin rfl j).val))

/-- The quenched bridge probability kernel on the product of all observation coordinates. -/
theorem exists_quenchedBridgeProductLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel))
    {I : Type*} [LinearOrder I] (a b : SpaceTime) (hab : a.2 < b.2)
    (time : I → ℝ) (htime : StrictMono time) (hbetween : ∀ i, time i ∈ Ioo a.2 b.2) :
    ∃ P : Kernel (NoiseTests → ℝ) (I → ℝ), IsMarkovKernel P ∧
      ∀ᵐ ω ∂whiteNoiseLaw, IsProjectiveLimit (α := fun _ : I ↦ ℝ) (P ω)
        (inhomogeneousBridgeFiniteLaw (quenchedSpaceTimeKernel Z ω) a b time) := by
  classical
  obtain ⟨S,hS,hSm,hgood⟩ := (ae_quenchedSpaceTimeKernel_composes Z).exists_measurable_mem
  let K := quenchedSpaceTimeKernel Z
  have hM (ω : NoiseTests → ℝ) : Measurable (Function.uncurry (K ω)) :=
    (measurable_quenchedSpaceTimeKernel Z hZ).comp (measurable_const.prodMk measurable_id)
  have hExist (ω : S) : ∃ P : Measure (I → ℝ), IsProbabilityMeasure P ∧
      IsProjectiveLimit (α := fun _ : I ↦ ℝ) P (inhomogeneousBridgeFiniteLaw (K ω) a b time) :=
    exists_projectiveLimit_inhomogeneousBridgeFiniteLaw (hgood ω ω.property).1 (hM ω) a b
      ((hgood ω ω.property).2 a b hab) (quenchedSpaceTimeKernel_ne_top Z ω a b)
      time htime hbetween
  choose D hD using hExist
  let P (ω : NoiseTests → ℝ) : Measure (I → ℝ) := if hω : ω ∈ S then D ⟨ω,hω⟩ else Measure.dirac 0
  have hProb (ω : NoiseTests → ℝ) : IsProbabilityMeasure (P ω) := by
    by_cases hω : ω ∈ S
    · simpa only [P, dite_eq_left hω] using (hD ⟨ω,hω⟩).1
    · simpa only [P, dite_eq_right hω] using (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : I → ℝ)))
  let _ (ω : NoiseTests → ℝ) := hProb ω
  have hMeas : Measurable P := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    intro A hA
    obtain ⟨J,V,hV,rfl⟩ := (mem_measurableCylinders A).mp hA
    let F (ω : NoiseTests → ℝ) : ℝ≥0∞ := inhomogeneousBridgeFiniteLaw (K ω) a b time J V
    have hF : Measurable F := (Measure.measurable_coe hV).comp
      (measurable_quenchedBridgeFiniteLaw Z hZ a b time J)
    have hEq (ω : NoiseTests → ℝ) : P ω (cylinder J V) =
        if ω ∈ S then F ω else Measure.dirac (0 : I → ℝ) (cylinder J V) := by
      by_cases hω : ω ∈ S
      · simp only [P,dite_eq_left hω,ite_eq_left hω]
        rw [cylinder, ← Measure.map_apply
          (J.measurable_restrict (X := fun _ : I ↦ ℝ)) hV, (hD ⟨ω,hω⟩).2 J]
      · simp only [P,dite_eq_right hω,ite_eq_right hω]
    simp only [hEq]
    exact hF.ite hSm measurable_const
  let L : Kernel (NoiseTests → ℝ) (I → ℝ) := ⟨P,hMeas⟩
  refine ⟨L,⟨hProb⟩,?_⟩
  filter_upwards [hS] with ω hω
  simpa only [L,P,Kernel.coe_mk,dite_eq_left hω] using (hD ⟨ω,hω⟩).2

private theorem heatBridgeSpaceTimeKernel_ne_top (a b : SpaceTime) :
    heatBridgeSpaceTimeKernel a b ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The weighted noise distribution used in annealed polymer laws. -/
@[expose] def bridgeWeightedNoise
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (a b : SpaceTime) :
    Measure (NoiseTests → ℝ) :=
  whiteNoiseLaw.withDensity (fun ω ↦ quenchedSpaceTimeKernel Z ω a b)

theorem ae_bridgeWeightedNoise_iff
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel)) {a b : SpaceTime} (hab : a.2 < b.2)
    (p : (NoiseTests → ℝ) → Prop) :
    (∀ᵐ ω ∂bridgeWeightedNoise Z a b, p ω) ↔ ∀ᵐ ω ∂whiteNoiseLaw, p ω := by
  have hm : Measurable (fun ω ↦ quenchedSpaceTimeKernel Z ω a b) :=
    (measurable_quenchedSpaceTimeKernel Z hZ).comp
      (measurable_id.prodMk (measurable_const (a := (a,b))))
  rw [bridgeWeightedNoise, ae_withDensity_iff hm]
  constructor
  · intro h
    filter_upwards [h, ae_quenchedSpaceTimeKernel_composes Z] with ω hω hP
    exact hω (hP.2 a b hab)
  · exact fun h ↦ h.mono fun _ hω _ ↦ hω

/-- The weighted law of the entire coordinate path agrees with the
deterministic heat-bridge law, up to the endpoint heat-kernel factor. -/
theorem bind_bridgeWeightedNoise_eq_heatBridge
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel))
    {I : Type*} [LinearOrder I] (a b : SpaceTime) (hab : a.2 < b.2)
    (time : I → ℝ) (htime : StrictMono time) (hbetween : ∀ i, time i ∈ Ioo a.2 b.2)
    (P : Kernel (NoiseTests → ℝ) (I → ℝ))
    (hP : ∀ᵐ ω ∂whiteNoiseLaw, IsProjectiveLimit (α := fun _ : I ↦ ℝ) (P ω)
      (inhomogeneousBridgeFiniteLaw (quenchedSpaceTimeKernel Z ω) a b time))
    (Q : Measure (I → ℝ)) [IsProbabilityMeasure Q]
    (hQ : IsProjectiveLimit (α := fun _ : I ↦ ℝ) Q (bridgeFiniteLaw fullChainKernel a b time)) :
    (bridgeWeightedNoise Z a b).bind P = heatBridgeSpaceTimeKernel a b • Q := by
  have hfinite (J : Finset I) :
      IsFiniteMeasure (heatBridgeSpaceTimeKernel a b • bridgeFiniteLaw fullChainKernel a b time J) := by
    rw [← hQ J]
    exact ⟨ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (heatBridgeSpaceTimeKernel_ne_top a b))
      (measure_lt_top _ _)⟩
  let _ (J : Finset I) := hfinite J
  have hQ' : IsProjectiveLimit (α := fun _ : I ↦ ℝ)
      (heatBridgeSpaceTimeKernel a b • Q)
      (fun J ↦ heatBridgeSpaceTimeKernel a b • bridgeFiniteLaw fullChainKernel a b time J) := by
    intro J
    rw [Measure.map_smul _ J.measurable_restrict.aemeasurable, hQ J]
  apply IsProjectiveLimit.unique _ hQ'
  intro J
  let r := J.restrict (π := fun _ : I ↦ ℝ)
  have hr : Measurable r := J.measurable_restrict
  let j := J.orderIsoOfFin rfl
  let τ (i : Fin J.card) := time (j i).val
  have hτ : StrictMono τ := htime.comp j.strictMono
  have hbetween' (i : Fin J.card) : τ i ∈ Ioo a.2 b.2 := hbetween _
  let e : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) := inhomogeneousBridgeCoordinates J
  have hE : e = bridgeCoordinates J := rfl
  have hm : Measurable (fun ω ↦ quenchedSpaceTimeKernel Z ω a b) :=
    (measurable_quenchedSpaceTimeKernel Z hZ).comp
      (measurable_id.prodMk (measurable_const (a := (a,b))))
  apply Measure.ext
  intro V hV
  have hMP : Measurable (fun ω ↦ P ω (r ⁻¹' V)) :=
    (Measure.measurable_coe (hV.preimage hr)).comp P.measurable
  rw [Measure.map_apply hr hV, Measure.bind_apply (hV.preimage hr) P.measurable.aemeasurable,
    bridgeWeightedNoise, lintegral_withDensity_eq_lintegral_mul whiteNoiseLaw hm hMP, smul_apply,
    smul_eq_mul, bridgeFiniteLaw, ← hE, Measure.map_apply e.measurable hV]
  refine (lintegral_congr_ae ?_).trans
    (lintegral_quenchedBridgeSkeletonLaw Z hZ a b hab τ hτ hbetween' _
      (hV.preimage e.measurable))
  filter_upwards [hP] with ω hω
  simp only [Pi.mul_apply]
  rw [← Measure.map_apply hr hV, show (P ω).map r =
    inhomogeneousBridgeFiniteLaw (quenchedSpaceTimeKernel Z ω) a b time J from hω J]
  rw [inhomogeneousBridgeFiniteLaw, Measure.map_apply (inhomogeneousBridgeCoordinates J).measurable hV]
  rfl

end HalfSpaceKPZ
