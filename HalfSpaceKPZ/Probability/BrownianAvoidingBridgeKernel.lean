module

public import HalfSpaceKPZ.Probability.BrownianBridgeVariableSoftLaw
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Algebra.Group.CompactOpen

/-! # Measurable conditional Brownian bridge laws with hard barriers -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

abbrev BrownianBridgeFamily (n : ℕ) := Fin n → C(ℝ≥0,ℝ)
abbrev BrownianBridgeBandParameters (n l u : ℕ) :=
  (Fin n → ℝ) × (Fin n → ℝ) × BrownianBridgeFamily l × BrownianBridgeFamily u

/-- Every consecutive-rank comparison and every barrier comparison is
strict throughout the bridge interval. An empty barrier family imposes
no constraint on its side. -/
@[expose] def brownianBridgeBandEvent {n l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) : Set (BrownianBridgeFamily n) :=
  {p | (∀ i j : Fin n, i < j → ∀ t ≤ T, p j t < p i t) ∧
    (∀ i j, ∀ t ≤ T, lower j t < p i t) ∧ (∀ i j, ∀ t ≤ T, p i t < upper j t)}

private theorem continuous_positive_on_compact_preimage {P : Type*} [TopologicalSpace P]
    (T : ℝ≥0) (f g : P → C(ℝ≥0,ℝ)) (hf : Continuous f) (hg : Continuous g) :
    IsOpen {p | ∀ t ≤ T, f p t < g p t} := by
  have hK : IsCompact (Iic T) := by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
  have hOpen := (ContinuousMap.isOpen_setOfPred_mapsTo (Y := ℝ) hK
    (isOpen_Ioi (a := (0:ℝ)))).preimage (hg.sub hf)
  convert hOpen using 1
  ext p
  change (∀ t ≤ T, f p t < g p t) ↔ ∀ t ∈ Iic T, 0 < (g p-f p) t
  simp only [sub_apply,sub_pos,mem_Iic]

@[expose] def jointBrownianBridgeBandEvent {n l u : ℕ} (T : ℝ≥0) :
    Set (BrownianBridgeBandParameters n l u × BrownianBridgeFamily n) :=
  {p | p.2 ∈ brownianBridgeBandEvent T p.1.2.2.1 p.1.2.2.2}

theorem isOpen_jointBrownianBridgeBandEvent {n l u : ℕ} (T : ℝ≥0) :
    IsOpen (jointBrownianBridgeBandEvent (n := n) (l := l) (u := u) T) := by
  let P := BrownianBridgeBandParameters n l u × BrownianBridgeFamily n
  let A (i j : Fin n) : Set P := if i < j then {p | ∀ t ≤ T, p.2 j t < p.2 i t} else univ
  let B (i : Fin n) (j : Fin l) : Set P := {p | ∀ t ≤ T, p.1.2.2.1 j t < p.2 i t}
  let D (i : Fin n) (j : Fin u) : Set P := {p | ∀ t ≤ T, p.2 i t < p.1.2.2.2 j t}
  have hEq : jointBrownianBridgeBandEvent T = ((⋂ i, ⋂ j, A i j) ∩ ((⋂ i, ⋂ j, B i j) ∩
      (⋂ i, ⋂ j, D i j))) := by
    ext p
    simp only [jointBrownianBridgeBandEvent,brownianBridgeBandEvent,mem_ofPred_eq,mem_inter_iff,mem_iInter,A,B,D]
    have hA (i j : Fin n) : p ∈ (if i < j then {p | ∀ t ≤ T, p.2 j t < p.2 i t} else univ) ↔
        (i < j → ∀ t ≤ T, p.2 j t < p.2 i t) := by by_cases h : i < j <;> simp [h]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨fun i j ↦ (hA i j).mpr (h₁ i j),h₂,h₃⟩
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨fun i j ↦ (hA i j).mp (h₁ i j),h₂,h₃⟩
  rw [hEq]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_).inter
    ((isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_))
  · unfold A
    split
    · exact continuous_positive_on_compact_preimage T _ _
        ((continuous_apply j).comp continuous_snd) ((continuous_apply i).comp continuous_snd)
    · exact isOpen_univ
  · exact continuous_positive_on_compact_preimage T _ _
      ((continuous_apply j).comp continuous_fst.snd.snd.fst) ((continuous_apply i).comp continuous_snd)
  · exact continuous_positive_on_compact_preimage T _ _
      ((continuous_apply i).comp continuous_snd) ((continuous_apply j).comp continuous_fst.snd.snd.snd)

/-- The strict ordering and wall constraints give a measurable event. -/
theorem measurableSet_brownianBridgeBandEvent {n l u : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u) :
    MeasurableSet (brownianBridgeBandEvent T lower upper : Set (BrownianBridgeFamily n)) := by
  let p : BrownianBridgeBandParameters n l u := (fun _ ↦ 0,fun _ ↦ 0,lower,upper)
  exact (isOpen_jointBrownianBridgeBandEvent T).measurableSet.preimage
    (measurable_prodMk_left (x := p))

@[expose] def continuousBridgeFamilyReferenceMap {n l u : ℕ} (σ : ℝ) {T : ℝ≥0} (_hT : 0 < T)
    (p : BrownianBridgeBandParameters n l u × BrownianBridgeFamily n) : BrownianBridgeFamily n :=
  fun i ↦ σ • brownianBridgePath T (p.1.1 i/σ) (p.1.2.1 i/σ) (p.2 i)

theorem continuous_continuousBridgeFamilyReferenceMap {n l u : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) : Continuous (continuousBridgeFamilyReferenceMap (n := n) (l := l) (u := u) σ hT) := by
  apply continuous_pi
  intro i
  have cD : Continuous (fun p : BrownianBridgeBandParameters n l u × BrownianBridgeFamily n ↦
      ((⟨T,hT⟩ : {t : ℝ≥0 // 0 < t}),(p.1.1 i)/σ,(p.1.2.1 i)/σ,p.2 i)) := by
    apply continuous_const.prodMk
    exact (((continuous_apply i).comp continuous_fst.fst).div_const _).prodMk
      ((((continuous_apply i).comp continuous_fst.snd.fst).div_const _).prodMk
        ((continuous_apply i).comp continuous_snd))
  exact (continuous_brownianBridgePath_positive.comp cD).const_smul σ

/-- Independent bridges with common diffusion coefficient and duration,
parameterized by their endpoints. -/
def brownianBridgeFamilyReferenceKernel {n l u : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (BrownianBridgeBandParameters n l u) (BrownianBridgeFamily n) :=
  (Kernel.id.prod (Kernel.const _ (Measure.pi (fun _ : Fin n ↦ brownianPathLaw)))).map
    (continuousBridgeFamilyReferenceMap σ hT)

instance {n l u : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (brownianBridgeFamilyReferenceKernel (n := n) (l := l) (u := u) σ hT) :=
  Kernel.IsMarkovKernel.map _ (continuous_continuousBridgeFamilyReferenceMap σ hT).measurable

/-- The bridge reference is the pushforward of independent Brownian
motions by the coordinatewise pinning map. -/
theorem brownianBridgeFamilyReferenceKernel_apply {n l u : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeBandParameters n l u) : brownianBridgeFamilyReferenceKernel σ hT p =
      (Measure.pi (fun _ : Fin n ↦ brownianPathLaw)).map
        (fun x i ↦ σ • brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ) (x i)) := by
  unfold brownianBridgeFamilyReferenceKernel
  have h := (continuous_continuousBridgeFamilyReferenceMap (n := n) (l := l) (u := u) σ hT).measurable
  rw [Kernel.map_apply _ h,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map h measurable_prodMk_left]
  rfl

/-- The reference family is normalized on the strict avoiding event.
When that event has zero reference mass, this kernel uses the reference
law so the formula still defines a Markov kernel at every parameter. -/
@[expose] def brownianAvoidingBridgeFamilyLaw {n l u : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeBandParameters n l u) : Measure (BrownianBridgeFamily n) :=
  let μ := brownianBridgeFamilyReferenceKernel σ hT p
  let A := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
  if μ A = 0 then μ else (μ A)⁻¹ • μ.restrict A

theorem measurable_brownianAvoidingBridgeFamilyLaw {n l u : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) :
    Measurable (brownianAvoidingBridgeFamilyLaw (n := n) (l := l) (u := u) σ hT) := by
  let μ := brownianBridgeFamilyReferenceKernel (n := n) (l := l) (u := u) σ hT
  let A := jointBrownianBridgeBandEvent (n := n) (l := l) (u := u) T
  have mA : MeasurableSet A := (isOpen_jointBrownianBridgeBandEvent T).measurableSet
  have m₀ : Measurable (fun p ↦ μ p (Prod.mk p ⁻¹' A)) := Kernel.measurable_kernel_prodMk_left mA
  apply Measure.measurable_measure.mpr
  intro V mV
  have m₁ : Measurable (fun p ↦ μ p (Prod.mk p ⁻¹' (Prod.snd ⁻¹' V ∩ A))) :=
    Kernel.measurable_kernel_prodMk_left ((measurable_snd mV).inter mA)
  have hEq (p : BrownianBridgeBandParameters n l u) : brownianAvoidingBridgeFamilyLaw σ hT p V =
      if μ p (Prod.mk p ⁻¹' A) = 0 then μ p V else
        (μ p (Prod.mk p ⁻¹' A))⁻¹*μ p (Prod.mk p ⁻¹' (Prod.snd ⁻¹' V ∩ A)) := by
    unfold brownianAvoidingBridgeFamilyLaw
    change (if μ p (Prod.mk p ⁻¹' A) = 0 then μ p else
      (μ p (Prod.mk p ⁻¹' A))⁻¹ • (μ p).restrict (Prod.mk p ⁻¹' A)) V = _
    by_cases h : μ p (Prod.mk p ⁻¹' A) = 0
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h,smul_apply,smul_eq_mul,Measure.restrict_apply mV]
      rfl
  simp_rw [hEq]
  exact Measurable.ite (m₀ (measurableSet_singleton _)) (Kernel.measurable_coe μ mV) (m₀.inv.mul m₁)

/-- A measurable family of probability kernels for Brownian bridges
conditioned on the ordered hard-barrier event. -/
@[expose] def brownianAvoidingBridgeFamilyKernel {n l u : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (BrownianBridgeBandParameters n l u) (BrownianBridgeFamily n) :=
  ⟨brownianAvoidingBridgeFamilyLaw σ hT,measurable_brownianAvoidingBridgeFamilyLaw σ hT⟩

instance {n l u : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (brownianAvoidingBridgeFamilyKernel (n := n) (l := l) (u := u) σ hT) := by
  constructor
  intro p
  unfold brownianAvoidingBridgeFamilyKernel brownianAvoidingBridgeFamilyLaw
  let μ := brownianBridgeFamilyReferenceKernel σ hT p
  let A : Set (BrownianBridgeFamily n) := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
  change IsProbabilityMeasure (if μ A = 0 then μ else (μ A)⁻¹ • μ.restrict A)
  split
  · infer_instance
  · rename_i hA
    constructor
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hA (measure_ne_top _ _)]

end HalfSpaceKPZ
