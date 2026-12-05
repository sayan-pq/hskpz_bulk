module

public import HalfSpaceKPZ.Polymer.UnboundPhaseStoppedGibbsLimit
public import HalfSpaceKPZ.Polymer.UnboundPhaseSoftResampling
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The stopped soft bridge identity for the unbound phase -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private noncomputable def unboundStoppedBridgeKernel (r : ℝ≥0) (K : ℝ) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    Kernel UnboundWindowPair C(ℝ≥0,ℝ) := by
  let Q (p : UnboundWindowPair) := unboundWindowStoppingPoint r K p.1
  have mQ : Measurable Q := (measurable_unboundWindowStoppingPoint r.property).comp measurable_fst
  let T (p : UnboundWindowPair) : {T : ℝ≥0 // 0 < T} :=
    ⟨(Q p).toNNReal,Real.toNNReal_pos.mpr (zero_lt_one.trans_le (unboundWindowStoppingPoint_mem r.property p.1).1.1)⟩
  have mT : Measurable T := (continuous_real_toNNReal.measurable.comp mQ).subtype_mk
  let J (p : UnboundWindowPair) : {T : ℝ≥0 // 0 < T} × ℝ × ℝ × C(ℝ≥0,ℝ) := (T p,p.1 0,p.1 (Q p),p.2)
  have mJ : Measurable J := mT.prodMk (((ContinuousMap.measurable_eval 0).comp measurable_fst).prodMk
    ((continuous_eval.measurable.comp (measurable_fst.prodMk mQ)).prodMk measurable_snd))
  exact ⟨_,(measurable_brownianBridgeSoftLaw H hH).comp mJ⟩

private theorem unboundStoppedBridgeKernel_apply (r : ℝ≥0) (K : ℝ) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (p : UnboundWindowPair) : unboundStoppedBridgeKernel r K H hH p =
      let ℓ := unboundWindowStoppingPoint r K p.1
      brownianBridgeSoftLaw ℓ.toNNReal (p.1 0) (p.1 ℓ) H p.2 := rfl

private instance (r : ℝ≥0) (K : ℝ) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x) :
    IsMarkovKernel (unboundStoppedBridgeKernel r K H hH) := ⟨fun p ↦ by
  rw [unboundStoppedBridgeKernel_apply,← coe_brownianBridgeSoftProbability _ _ _ _ hH]
  infer_instance⟩

private theorem map_compProd_eq_map_of_integral {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {ρ : Measure X} [IsFiniteMeasure ρ]
    {κ : Kernel X Y} [IsMarkovKernel κ] {S : Y → Z} {R : X → Z} (mS : Measurable S) (mR : Measurable R)
    (h : ∀ g : Z →ᵇ ℝ, (∫ p, ∫ y, g (S y) ∂κ p ∂ρ) = ∫ p, g (R p) ∂ρ) :
    (ρ.compProd κ).map (S ∘ Prod.snd) = ρ.map R := by
  let μ₁ : FiniteMeasure Z := ⟨(ρ.compProd κ).map (S ∘ Prod.snd),inferInstance⟩
  let μ₂ : FiniteMeasure Z := ⟨ρ.map R,inferInstance⟩
  apply congrArg FiniteMeasure.toMeasure (show μ₁ = μ₂ from ?_)
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro g
  change (∫ u, g u ∂(ρ.compProd κ).map (S ∘ Prod.snd)) = ∫ u, g u ∂ρ.map R
  rw [integral_map (mS.comp measurable_snd).aemeasurable g.continuous.aestronglyMeasurable,
    integral_map mR.aemeasurable g.continuous.aestronglyMeasurable]
  have hInt : Integrable (fun p : X × Y ↦ g (S p.2)) (ρ.compProd κ) :=
    Integrable.of_bound (g.measurable.comp (mS.comp measurable_snd)).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun p ↦ g.norm_coe_le_norm _)
  change (∫ p : X × Y, g (S p.2) ∂ρ.compProd κ) = _
  rw [Measure.integral_compProd hInt]
  exact h g

/-- The survival event in the stopped bridge identity follows from the
bounded-continuous-test version of the fixed-window Gibbs law. -/
theorem lintegral_unboundStoppedSoftLaw_eq_of_fixedWindow {ν : Measure UnboundWindowPair} [IsFiniteMeasure ν]
    {H : C(ℝ,ℝ)} (hH : ∀ x, 0 ≤ H x) {r : ℝ≥0} (hr : r ≤ 1) {K : ℝ}
    (hFixed : UnboundFixedWindowSoftResampling ν H r) :
    let A := unboundRightWindowHit r K ∩ {f | 2*K ≤ f 0}
    (∫⁻ p in Prod.fst ⁻¹' A,
      let ℓ := unboundWindowStoppingPoint r K p.1
      brownianBridgeSoftLaw ℓ.toNNReal (p.1 0) (p.1 ℓ) H p.2 {f | ∀ y ≤ r, K ≤ f y} ∂ν) =
      (ν.map Prod.fst) (A ∩ unboundLeftWindowAbove r K) := by
  intro A
  let E : Set UnboundWindowPair := Prod.fst ⁻¹' A
  let ρ := ν.restrict E
  let κ := unboundStoppedBridgeKernel r K H hH
  let S (f : C(ℝ≥0,ℝ)) := f.restrict (Icc (0:ℝ≥0) r)
  let R (p : UnboundWindowPair) := unboundTopLeftTrace r p.1
  have mS : Measurable S := (ContinuousMap.continuous_restrict _).measurable
  have mR : Measurable R := ((ContinuousMap.continuous_precomp _).comp continuous_fst).measurable
  have hMeasure : (ρ.compProd κ).map (S ∘ Prod.snd) = ρ.map R := by
    apply map_compProd_eq_map_of_integral mS mR
    intro g
    simp only [κ,unboundStoppedBridgeKernel_apply]
    exact integral_unboundStoppedSoftLaw_eq_of_fixedWindow hH hr (K := K) hFixed g
  let B : Set C(UnboundLeftInterval r,ℝ) := {f | ∀ y, K ≤ f y}
  have mB : MeasurableSet B := by
    rw [show B = ⋂ y : UnboundLeftInterval r, {f : C(UnboundLeftInterval r,ℝ) | K ≤ f y} by ext f; simp [B]]
    exact (isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_eval_const y)).measurableSet
  have hS : S ⁻¹' B = {f | ∀ y ≤ r, K ≤ f y} := by
    ext f
    change (∀ y : UnboundLeftInterval r, K ≤ f y.val) ↔ ∀ y ≤ r, K ≤ f y
    exact ⟨fun h y hy ↦ h ⟨y,zero_le,hy⟩,fun h y ↦ h y.val y.property.2⟩
  have hR : R ⁻¹' B = Prod.fst ⁻¹' unboundLeftWindowAbove r K := by
    ext p
    change (∀ y : UnboundLeftInterval r, K ≤ p.1 (y.val:ℝ)) ↔ ∀ y ∈ Icc (0:ℝ) (r:ℝ), K ≤ p.1 y
    constructor
    · intro h y hy
      have hy' : y.toNNReal ≤ r := by
        exact_mod_cast ((Real.coe_toNNReal _ hy.1).trans_le hy.2)
      simpa only [Real.coe_toNNReal _ hy.1] using h ⟨y.toNNReal,zero_le,hy'⟩
    · intro h y
      exact h _ ⟨y.val.property,by exact_mod_cast y.property.2⟩
  have mA : MeasurableSet A := (isClosed_unboundRightWindowHit _ _).measurableSet.inter
    (measurableSet_le measurable_const (ContinuousMap.measurable_eval _))
  have mL := (isClosed_unboundLeftWindowAbove r K).measurableSet
  have hEq := congrArg (fun μ : Measure C(UnboundLeftInterval r,ℝ) ↦ μ B) hMeasure
  change (ρ.compProd κ).map (S ∘ Prod.snd) B = ρ.map R B at hEq
  rw [Measure.map_apply (mS.comp measurable_snd) mB,Measure.map_apply mR mB,
    Measure.compProd_apply ((mS.comp measurable_snd) mB),hR,Measure.restrict_apply (measurable_fst mL)] at hEq
  have hSection (p : UnboundWindowPair) : Prod.mk p ⁻¹' ((S ∘ Prod.snd) ⁻¹' B) = {f | ∀ y ≤ r, K ≤ f y} := hS
  simp only [hSection,κ,unboundStoppedBridgeKernel_apply] at hEq
  have hMap : ν (Prod.fst ⁻¹' unboundLeftWindowAbove r K ∩ E) = (ν.map Prod.fst) (A ∩ unboundLeftWindowAbove r K) := by
    rw [Measure.map_apply measurable_fst (mA.inter mL),preimage_inter,inter_comm]
  exact hEq.trans hMap

/-- The exact deterministic-window input on the joint scaled top and
second-curve law, prior to stopping the right endpoint. -/
@[expose] def RobinUnboundFixedWindowSoftResampling : Prop :=
  ∀ {b t x : ℝ}, 0 ≤ b → 1 ≤ t → 0 < x → ∀ (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (W : (NoiseTests → ℝ) → C(ℝ,ℝ)), Measurable W →
    (∀ᵐ ω ∂whiteNoiseLaw, ∀ y, W ω y = unboundWindowProfile ht R x y ω) →
    ∀ {r : ℝ≥0}, r ≤ 1/6 →
      ∃ ν : Measure UnboundWindowPair, ν.map Prod.fst = whiteNoiseLaw.map W ∧
        UnboundFixedWindowSoftResampling ν (unboundWindowHamiltonian t) r

theorem robinUnboundStoppedSoftResampling_of_fixedWindow (hFixed : RobinUnboundFixedWindowSoftResampling) :
    RobinUnboundStoppedSoftResampling := by
  unfold RobinUnboundStoppedSoftResampling
  intro b t x hb ht₁ hx ht R W mW hW r hr K hK
  obtain ⟨ν,hν,hLaw⟩ := hFixed hb ht₁ hx ht R W mW hW hr
  have : IsProbabilityMeasure (whiteNoiseLaw.map W) :=
    (Measure.isProbabilityMeasure_map_iff mW.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (by
    rw [hν]
    infer_instance)
  refine ⟨ν,hν,?_⟩
  rw [← hν]
  exact lintegral_unboundStoppedSoftLaw_eq_of_fixedWindow (nonneg_unboundWindowHamiltonian _)
    (hr.trans (by exact_mod_cast (by norm_num : (1:ℝ)/6 ≤ 1))) hLaw

end HalfSpaceKPZ.Polymer
