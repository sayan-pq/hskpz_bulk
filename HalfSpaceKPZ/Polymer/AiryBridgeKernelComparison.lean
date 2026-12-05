module

public import HalfSpaceKPZ.Polymer.AiryBridgeRepresentation

/-! # Conditional bridge kernels and the total-variation comparison in DV 7.2 -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The conditioning data in DV (62), with the lower wall recorded in
local time on each slab. -/
abbrev AiryBridgeExterior (n m : ℕ) := AiryBridgePins n m × (Fin m → C(ℝ≥0,ℝ))

private theorem measurable_strictlyBelowThroughout {W : Type*} [TopologicalSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W] (T : ℝ≥0)
    {f g : W → C(ℝ≥0,ℝ)} (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet {w | ∀ s ≤ T, f w s < g w s} := by
  have hK : IsCompact (Iic T) := by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
  have hOpen := (ContinuousMap.isOpen_setOfPred_mapsTo (Y := ℝ) hK
    (isOpen_Ioi (a := (0:ℝ)))).preimage (hg.sub hf)
  have he : {w | ∀ s ≤ T, f w s < g w s} =
      (fun w ↦ g w-f w) ⁻¹' {u : C(ℝ≥0,ℝ) | Set.MapsTo u (Iic T) (Ioi 0)} := by
    ext w
    change (∀ s ≤ T, f w s < g w s) ↔ ∀ s ∈ Iic T, 0 < (g w-f w) s
    simp only [mem_Iic,sub_apply,sub_pos]
  rw [he]
  exact hOpen.measurableSet

abbrev AiryBridgeJoint (n m : ℕ) := AiryBridgeExterior n m × AiryBridgeSlabs n m

private theorem measurable_adjacentOrder {n m : ℕ} (T : ℝ≥0) (r : Fin m) (i : Fin n) :
    MeasurableSet {p : AiryBridgeJoint n m | ∀ s ≤ T, p.2 r i.succ s < p.2 r i.castSucc s} := by
  have hr : Continuous (fun p : AiryBridgeJoint n m ↦ p.2 r) := (continuous_apply r).comp continuous_snd
  exact measurable_strictlyBelowThroughout T ((continuous_apply i.succ).comp hr)
    ((continuous_apply i.castSucc).comp hr)

private theorem measurable_closeEdge {n m : ℕ} (δ : ℝ) (r : Fin m) (i : Fin n) :
    MeasurableSet {p : AiryBridgeJoint n m | airyBridgeCloseEdge δ p.1.1 r i} :=
  (isClosed_airyBridgeCloseEdge δ r i).measurableSet.preimage measurable_fst.fst

private theorem measurable_bottomOrder {n m : ℕ} (T : ℝ≥0) :
    MeasurableSet {p : AiryBridgeJoint n m | ∀ r s, s ≤ T → p.1.2 r s < p.2 r (Fin.last n) s} := by
  have he : {p : AiryBridgeJoint n m | ∀ r s, s ≤ T → p.1.2 r s < p.2 r (Fin.last n) s} =
      ⋂ r : Fin m, {p : AiryBridgeJoint n m | ∀ s ≤ T, p.1.2 r s < p.2 r (Fin.last n) s} := by
    ext p; simp only [mem_iInter,mem_ofPred_eq]
  rw [he]
  apply MeasurableSet.iInter
  intro r
  have hr : Continuous (fun p : AiryBridgeJoint n m ↦ p.2 r) := (continuous_apply r).comp continuous_snd
  exact measurable_strictlyBelowThroughout T ((continuous_apply r).comp continuous_fst.snd)
    ((continuous_apply (Fin.last n)).comp hr)

/-- The jointly measurable acceptance event for the representation of
DV Definition 7.1. -/
@[expose] def airyBridgeCloseEvent (n m : ℕ) (T : ℝ≥0) (δ : ℝ) : Set (AiryBridgeJoint n m) :=
  {p | airyBridgeCloseOrder T δ p.1.1 p.2}

theorem measurableSet_airyBridgeCloseEvent (n m : ℕ) (T : ℝ≥0) (δ : ℝ) :
    MeasurableSet (airyBridgeCloseEvent n m T δ) := by
  have he : airyBridgeCloseEvent n m T δ = ⋂ (r : Fin m) (i : Fin n),
      ({p : AiryBridgeJoint n m | airyBridgeCloseEdge δ p.1.1 r i}ᶜ ∪
        {p : AiryBridgeJoint n m | ∀ s ≤ T, p.2 r i.succ s < p.2 r i.castSucc s}) := by
    ext p
    simp only [airyBridgeCloseEvent,airyBridgeCloseOrder,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,
      or_iff_not_imp_left,not_not]
  rw [he]
  exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun i ↦
    (measurable_closeEdge δ r i).compl.union (measurable_adjacentOrder T r i)

/-- Full hard constraints, including the lower wall. -/
@[expose] def airyBridgeFullEvent (n m : ℕ) (T : ℝ≥0) : Set (AiryBridgeJoint n m) :=
  {p | airyBridgeFullOrder T p.1.2 p.2}

theorem measurableSet_airyBridgeFullEvent (n m : ℕ) (T : ℝ≥0) :
    MeasurableSet (airyBridgeFullEvent n m T) := by
  have he : airyBridgeFullEvent n m T = ((⋂ (r : Fin m) (i : Fin n), {p : AiryBridgeJoint n m | ∀ s ≤ T,
      p.2 r i.succ s < p.2 r i.castSucc s}) ∩
        {p | ∀ r s, s ≤ T → p.1.2 r s < p.2 r (Fin.last n) s}) := by
    ext p; simp only [airyBridgeFullEvent,airyBridgeFullOrder,mem_inter_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun i ↦ measurable_adjacentOrder T r i).inter
    (measurable_bottomOrder T)

/-- Hybrid acceptance event for an exterior-measurable choice of cuts. -/
@[expose] def airyBridgeHybridEvent {n m : ℕ} (T : ℝ≥0) (δ : ℝ)
    (cut : AiryBridgeExterior n m → Fin m → Fin (n+1)) : Set (AiryBridgeJoint n m) :=
  {p | airyBridgeHybridOrder T δ p.1.1 (cut p.1) p.1.2 p.2}

theorem measurableSet_airyBridgeHybridEvent {n m : ℕ} (T : ℝ≥0) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut) :
    MeasurableSet (airyBridgeHybridEvent T δ cut) := by
  have h₁ (r : Fin m) (i : Fin n) : MeasurableSet {p : AiryBridgeJoint n m | i.succ < cut p.1 r} :=
    measurableSet_lt measurable_const (((measurable_pi_apply r).comp mc).comp measurable_fst)
  have h₂ (r : Fin m) (i : Fin n) : MeasurableSet {p : AiryBridgeJoint n m | cut p.1 r ≤ i.castSucc} :=
    measurableSet_le (((measurable_pi_apply r).comp mc).comp measurable_fst) measurable_const
  let O (r : Fin m) (i : Fin n) := {p : AiryBridgeJoint n m | ∀ s ≤ T, p.2 r i.succ s < p.2 r i.castSucc s}
  have he : airyBridgeHybridEvent T δ cut =
      (⋂ r : Fin m, ⋂ i : Fin n,
        (({p : AiryBridgeJoint n m | i.succ < cut p.1 r} ∩ {p | airyBridgeCloseEdge δ p.1.1 r i})ᶜ ∪ O r i)) ∩
      ((⋂ r : Fin m, ⋂ i : Fin n, ({p : AiryBridgeJoint n m | cut p.1 r ≤ i.castSucc}ᶜ ∪ O r i)) ∩
        {p | ∀ r s, s ≤ T → p.1.2 r s < p.2 r (Fin.last n) s}) := by
    ext p
    simp only [airyBridgeHybridEvent,airyBridgeHybridOrder,O,mem_ofPred_eq,mem_inter_iff,mem_iInter,
      mem_compl_iff,mem_union,or_iff_not_imp_left,not_not,and_imp]
  rw [he]
  refine (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun i ↦
    ((h₁ r i).inter (measurable_closeEdge δ r i)).compl.union (measurable_adjacentOrder T r i)).inter ?_
  exact (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun i ↦
    (h₂ r i).compl.union (measurable_adjacentOrder T r i)).inter (measurable_bottomOrder T)

theorem airyBridgeFullEvent_subset_hybrid {n m : ℕ} (T : ℝ≥0) (δ : ℝ)
    (cut : AiryBridgeExterior n m → Fin m → Fin (n+1)) :
    airyBridgeFullEvent n m T ⊆ airyBridgeHybridEvent T δ cut :=
  fun _ h ↦ (show airyBridgeFullOrder _ _ _ from h).hybrid

theorem airyBridgeFullEvent_subset_close (n m : ℕ) (T : ℝ≥0) (δ : ℝ) :
    airyBridgeFullEvent n m T ⊆ airyBridgeCloseEvent n m T δ :=
  fun _ h r i _ ↦ (show airyBridgeFullOrder _ _ _ from h).1 r i

private def airyBridgePinFamily {n m : ℕ} (r : Fin m)
    (p : AiryBridgeJoint n m) : BrownianBridgeBandParameters (n+1) 0 0 × BrownianBridgeFamily (n+1) :=
  ((p.1.1 r.castSucc,p.1.1 r.succ,Fin.elim0,Fin.elim0),p.2 r)

private theorem continuous_airyBridgePinFamily {n m : ℕ} (r : Fin m) :
    Continuous (airyBridgePinFamily (n := n) r) :=
  (((continuous_apply r.castSucc).comp continuous_fst.fst).prodMk
    (((continuous_apply r.succ).comp continuous_fst.fst).prodMk
      (continuous_const.prodMk continuous_const))).prodMk ((continuous_apply r).comp continuous_snd)

private def airyBridgePinSlabs {n m : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : AiryBridgeJoint n m) : AiryBridgeSlabs n m :=
  fun r ↦ continuousBridgeFamilyReferenceMap σ hT (airyBridgePinFamily r p)

private theorem continuous_airyBridgePinSlabs {n m : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Continuous (airyBridgePinSlabs (n := n) (m := m) σ hT) :=
  continuous_pi fun r ↦ (continuous_continuousBridgeFamilyReferenceMap σ hT).comp
    (continuous_airyBridgePinFamily r)

/-- All slab bridges sampled independently with the given pins. -/
def airyBridgeReferenceKernel (n m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (AiryBridgeExterior n m) (AiryBridgeSlabs n m) :=
  (Kernel.id.prod (Kernel.const _ (Measure.pi (fun _ : Fin m ↦
    Measure.pi (fun _ : Fin (n+1) ↦ brownianPathLaw))))).map (airyBridgePinSlabs σ hT)

instance (n m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (airyBridgeReferenceKernel n m σ hT) :=
  Kernel.IsMarkovKernel.map _ (continuous_airyBridgePinSlabs σ hT).measurable

/-- The law of the independently pinned slabs is the product of their
independent bridge family reference laws. -/
theorem airyBridgeReferenceKernel_apply_pi (n m : ℕ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (z : AiryBridgeExterior n m) :
    airyBridgeReferenceKernel n m σ hT z = Measure.pi (fun r : Fin m ↦
      brownianBridgeFamilyReferenceKernel σ hT
        ((z.1 r.castSucc,z.1 r.succ,Fin.elim0,Fin.elim0) : BrownianBridgeBandParameters (n+1) 0 0)) := by
  unfold airyBridgeReferenceKernel
  have h := (continuous_airyBridgePinSlabs (n := n) (m := m) σ hT).measurable
  rw [Kernel.map_apply _ h,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map h measurable_prodMk_left]
  let M : Measure (BrownianBridgeFamily (n+1)) := Measure.pi (fun _ ↦ brownianPathLaw)
  let pins (r : Fin m) : BrownianBridgeBandParameters (n+1) 0 0 :=
    (z.1 r.castSucc,z.1 r.succ,Fin.elim0,Fin.elim0)
  let F (r : Fin m) (p : BrownianBridgeFamily (n+1)) := continuousBridgeFamilyReferenceMap σ hT (pins r,p)
  change (Measure.pi fun _ : Fin m ↦ M).map (fun p r ↦ F r (p r)) =
    Measure.pi (fun r ↦ brownianBridgeFamilyReferenceKernel σ hT (pins r))
  have hF (r : Fin m) : brownianBridgeFamilyReferenceKernel σ hT (pins r) = M.map (F r) :=
    brownianBridgeFamilyReferenceKernel_apply σ hT (pins r)
  have (r : Fin m) : IsProbabilityMeasure (M.map (F r)) := hF r ▸ inferInstance
  simp_rw [hF]
  exact Measure.pi_map_pi (fun r ↦ ((continuous_continuousBridgeFamilyReferenceMap (n := n+1)
    (l := 0) (u := 0) σ hT).measurable.comp (measurable_prodMk_left (x := pins r))).aemeasurable)

/-- The bridge representation as a kernel. The close-edge ordering
is equivalent to ordering within each graph component. -/
def airyCloseBridgeKernel (n m : ℕ) {T : ℝ≥0} (hT : 0 < T) (δ : ℝ) :
    Kernel (AiryBridgeExterior n m) (AiryBridgeSlabs n m) :=
  conditionKernelOnEvent (airyBridgeReferenceKernel n m (Real.sqrt 2) hT)
    (airyBridgeCloseEvent n m T δ) (measurableSet_airyBridgeCloseEvent n m T δ)

/-- Fully ordered bridges conditioned also to lie above the lower wall. -/
@[expose] def airyFullBridgeKernel (n m : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (AiryBridgeExterior n m) (AiryBridgeSlabs n m) :=
  conditionKernelOnEvent (airyBridgeReferenceKernel n m (Real.sqrt 2) hT)
    (airyBridgeFullEvent n m T) (measurableSet_airyBridgeFullEvent n m T)

/-- The intermediate process in the proof of DV Theorem 7.2. -/
def airyHybridBridgeKernel {n m : ℕ} {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut) :
    Kernel (AiryBridgeExterior n m) (AiryBridgeSlabs n m) :=
  conditionKernelOnEvent (airyBridgeReferenceKernel n m (Real.sqrt 2) hT)
    (airyBridgeHybridEvent T δ cut) (measurableSet_airyBridgeHybridEvent T δ mc)

instance (n m : ℕ) {T : ℝ≥0} (hT : 0 < T) (δ : ℝ) : IsMarkovKernel (airyCloseBridgeKernel n m hT δ) := by
  unfold airyCloseBridgeKernel
  infer_instance

instance (n m : ℕ) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (airyFullBridgeKernel n m hT) := by
  unfold airyFullBridgeKernel
  infer_instance

instance {n m : ℕ} {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut) :
    IsMarkovKernel (airyHybridBridgeKernel hT δ mc) := by
  unfold airyHybridBridgeKernel
  infer_instance

theorem airyCloseBridgeKernel_apply {n m : ℕ} {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    (z : AiryBridgeExterior n m)
    (h : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeCloseEvent n m T δ) ≠ 0) :
    airyCloseBridgeKernel n m hT δ z = (airyBridgeReferenceKernel n m (Real.sqrt 2) hT z)[|
      Prod.mk z ⁻¹' airyBridgeCloseEvent n m T δ] :=
  conditionKernelOnEvent_apply _ _ z h

theorem airyCloseBridgeKernel_absolutelyContinuous {n m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (δ : ℝ) (z : AiryBridgeExterior n m) :
    airyCloseBridgeKernel n m hT δ z ≪ airyBridgeReferenceKernel n m (Real.sqrt 2) hT z := by
  unfold airyCloseBridgeKernel
  change (if _ = 0 then _ else _) ≪ _
  split
  · exact Measure.AbsolutelyContinuous.rfl
  · exact cond_absolutelyContinuous

theorem airyHybridBridgeKernel_apply {n m : ℕ} {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (z : AiryBridgeExterior n m)
    (h : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut) ≠ 0) :
    airyHybridBridgeKernel hT δ mc z = (airyBridgeReferenceKernel n m (Real.sqrt 2) hT z)[|
      Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut] :=
  conditionKernelOnEvent_apply _ _ z h

/-- The fully ordered law is the hybrid law conditioned on acceptance of
all Gibbs constraints. This identifies the extra constraints in DV (64). -/
theorem airyFullBridgeKernel_eq_cond_hybrid {n m : ℕ} {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut) (z : AiryBridgeExterior n m)
    (h : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z (Prod.mk z ⁻¹' airyBridgeFullEvent n m T) ≠ 0) :
    airyFullBridgeKernel n m hT z = (airyHybridBridgeKernel hT δ mc z)[|Prod.mk z ⁻¹' airyBridgeFullEvent n m T] := by
  let A := airyBridgeHybridEvent T δ cut
  let B := airyBridgeFullEvent n m T
  have mA : MeasurableSet A := measurableSet_airyBridgeHybridEvent T δ mc
  have mB : MeasurableSet B := measurableSet_airyBridgeFullEvent n m T
  have hAB : A ∩ B = B := inter_eq_right.mpr (airyBridgeFullEvent_subset_hybrid T δ cut)
  have h' := conditionKernelOnEvent_apply_inter (airyBridgeReferenceKernel n m (Real.sqrt 2) hT) mA mB z
    (by rwa [hAB])
  have hEq : conditionKernelOnEvent (airyBridgeReferenceKernel n m (Real.sqrt 2) hT)
      (A ∩ B) (mA.inter mB) = airyFullBridgeKernel n m hT := by
    unfold airyFullBridgeKernel
    unfold conditionKernelOnEvent
    ext x S mS
    simp only [hAB,B]
  rw [hEq] at h'
  exact h'

/-- The hybrid-to-Gibbs total variation bound on any measurable readout.
The exterior data are integrated out in the same comparison. -/
theorem airyBridge_tvDist_full_hybrid_le {n m : ℕ} {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (ν : Measure (AiryBridgeExterior n m)) [IsProbabilityMeasure ν]
    (h : ∀ᵐ z ∂ν, airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeFullEvent n m T) ≠ 0)
    {Y : Type*} [MeasurableSpace Y] (f : AiryBridgeJoint n m → Y) (mf : Measurable f) :
    etvDist ((ν ⊗ₘ airyHybridBridgeKernel hT δ mc).map f) ((ν ⊗ₘ airyFullBridgeKernel n m hT).map f)
      ≤ 2*(ν ⊗ₘ airyHybridBridgeKernel hT δ mc) (airyBridgeFullEvent n m T)ᶜ := by
  apply etvDist_map_compProd_le_two_mul_rejection ν _ _ (measurableSet_airyBridgeFullEvent n m T) _ f mf
  filter_upwards [h] with z hz
  have he := airyFullBridgeKernel_eq_cond_hybrid hT δ mc z hz
  have h' : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut) ≠ 0 :=
    (measure_pos_of_superset (preimage_mono (airyBridgeFullEvent_subset_hybrid T δ cut)) hz).ne'
  refine ⟨?_,he⟩
  rw [airyHybridBridgeKernel,conditionKernelOnEvent_apply _ _ z h',cond_apply (measurable_prodMk_left
    (measurableSet_airyBridgeHybridEvent T δ mc)),← preimage_inter,
    inter_eq_right.mpr (airyBridgeFullEvent_subset_hybrid T δ cut)]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hz

end HalfSpaceKPZ.Polymer
