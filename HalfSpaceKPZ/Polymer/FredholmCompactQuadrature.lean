module

public import HalfSpaceKPZ.Polymer.FredholmFiniteAtomic
public import HalfSpaceKPZ.Polymer.FredholmRegionLimit
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! # Compact Fredholm quadrature by finite measurable partitions -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology
local infixr:25 " →ₛ " => SimpleFunc

namespace HalfSpaceKPZ.Polymer

private def simpleFuncRangeMap {X : Type*} [MeasurableSpace X] (q : X →ₛ X) :
    X → Set.range q :=
  fun x ↦ ⟨q x, mem_range_self x⟩

private theorem measurable_simpleFuncRangeMap {X : Type*} [MeasurableSpace X] (q : X →ₛ X) :
    Measurable (simpleFuncRangeMap q) :=
  q.measurable.subtype_mk

/-- The weighted matrix determinant of a finite measurable partition. The
weight of a node is the measure of its whole fibre. -/
def simpleFuncFredholmDet {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : X →ₛ X) (K : X → X → ℝ) : ℝ := by
  classical
  let _ := q.finite_range.fintype
  exact (1 - Matrix.of (fun i j : Set.range q ↦ K i.val j.val) *
    Matrix.diagonal (fun j : Set.range q ↦ μ.real (q ⁻¹' {j.val}))).det

/-- Pullback of the finite weighted kernel through the partition preserves
all Fredholm coefficients and their sum. -/
theorem simpleFuncFredholmDet_eq_gramFredholmDet {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ]
    (q : X →ₛ X) (K : X → X → ℝ) :
    simpleFuncFredholmDet μ q K = gramFredholmDet μ (fun x y ↦ K (q x) (q y)) := by
  classical
  let _ := q.finite_range.fintype
  let p := simpleFuncRangeMap q
  have hp : Measurable p := measurable_simpleFuncRangeMap q
  let L (i j : Set.range q) := K i.val j.val
  have hL : Measurable (Function.uncurry L) := measurable_of_countable _
  have hPres : MeasurePreserving p μ (μ.map p) := ⟨hp,rfl⟩
  have hmap : μ.map p = ∑ j : Set.range q, ENNReal.ofReal (μ.real (q ⁻¹' {j.val})) • Measure.dirac j := by
    rw [Measure.map_eq_sum μ p hp, Measure.sum_fintype]
    apply Finset.sum_congr rfl
    intro j _
    have he : p ⁻¹' {j} = q ⁻¹' {j.val} := by
      ext x
      simp only [p,simpleFuncRangeMap,mem_preimage,mem_singleton_iff,Subtype.ext_iff]
    rw [he, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  change _ = gramFredholmDet μ (fun x y ↦ L (p x) (p y))
  rw [gramFredholmDet_eq_of_measurePreserving hPres L hL, hmap,
    gramFredholmDet_finite_atomic (fun j : Set.range q ↦ μ.real (q ⁻¹' {j.val}))
      (fun _ ↦ ENNReal.toReal_nonneg)]
  rfl

private def approxOnOrConstant {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (P : Set X) (x₀ : X) (n : ℕ) : X →ₛ X := by
  classical
  exact if h : P.Nonempty then
    SimpleFunc.approxOn id measurable_id P h.choose h.choose_spec n
    else SimpleFunc.const X x₀

private theorem approxOnOrConstant_mem {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {P : Set X} (x₀ : X) (n : ℕ) {x : X}
    (hx : x ∈ P) : approxOnOrConstant P x₀ n x ∈ P := by
  simp only [approxOnOrConstant, show P.Nonempty from ⟨x,hx⟩, ↓reduceDIte]
  exact SimpleFunc.approxOn_mem measurable_id _ _ _

private theorem tendsto_approxOnOrConstant {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {P : Set X} (x₀ : X) {x : X} (hx : x ∈ P) :
    Tendsto (fun n ↦ approxOnOrConstant P x₀ n x) atTop (𝓝 x) := by
  simp only [approxOnOrConstant, show P.Nonempty from ⟨x,hx⟩, ↓reduceDIte]
  exact SimpleFunc.tendsto_approxOn measurable_id _ (subset_closure hx)

/-- A measurable mask can be respected exactly by finite measurable
partitions whose representatives converge to the original points. -/
theorem exists_mask_preserving_simpleFunc {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (S T : Set X) (mT : MeasurableSet T) :
    ∃ q : ℕ → (X →ₛ X),
      (∀ n x, x ∈ S → q n x ∈ S ∧ (q n x ∈ T ↔ x ∈ T)) ∧
      (∀ x ∈ S, Tendsto (fun n ↦ q n x) atTop (𝓝 x)) := by
  classical
  let x₀ : X := Classical.choice inferInstance
  let q (n : ℕ) := SimpleFunc.piecewise T mT
    (approxOnOrConstant (S ∩ T) x₀ n) (approxOnOrConstant (S \ T) x₀ n)
  refine ⟨q,?_ ,?_⟩
  · intro n x hx
    by_cases h : x ∈ T
    · have hm := approxOnOrConstant_mem x₀ n (show x ∈ S ∩ T from ⟨hx,h⟩)
      simp [q, SimpleFunc.piecewise, h, hm.1, hm.2]
    · have hm := approxOnOrConstant_mem x₀ n (show x ∈ S \ T from ⟨hx,h⟩)
      simp [q, SimpleFunc.piecewise, h, hm.1, hm.2]
  · intro x hx
    by_cases h : x ∈ T
    · simpa [q, SimpleFunc.piecewise, h] using
        tendsto_approxOnOrConstant x₀ (show x ∈ S ∩ T from ⟨hx,h⟩)
    · simpa [q, SimpleFunc.piecewise, h] using
        tendsto_approxOnOrConstant x₀ (show x ∈ S \ T from ⟨hx,h⟩)

/-- The mass of the portion of a fibre within a mask equals its total
mass for selected nodes and is zero otherwise. -/
theorem map_restrict_simpleFunc_of_mask {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) (q : X →ₛ X) {T : Set X} (mT : MeasurableSet T)
    (h : ∀ᵐ x ∂μ, q x ∈ T ↔ x ∈ T) :
    (μ.restrict T).map q = (μ.map q).restrict T := by
  rw [Measure.restrict_map q.measurable mT]
  have hEq : T =ᵐ[μ] q ⁻¹' T := h.mono fun _ hx ↦ hx.symm
  rw [Measure.restrict_congr_set hEq]

private theorem measurable_simpleFuncKernelPullback {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] (q : X →ₛ X) (K : X → X → ℝ) :
    Measurable (Function.uncurry (fun x y ↦ K (q x) (q y))) := by
  let p := simpleFuncRangeMap q
  let _ := q.finite_range.fintype
  have hp : Measurable p := measurable_simpleFuncRangeMap q
  let L (x y : Set.range q) := K x.val y.val
  exact (measurable_of_countable (Function.uncurry L)).comp
    ((hp.comp measurable_fst).prodMk (hp.comp measurable_snd))

/-- The compact matrix quadrature also permits the kernel to vary with the
partition, provided the pulled-back entries have a common row envelope. -/
theorem tendsto_simpleFuncFredholmDet_of_kernelLimit {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ]
    {S : Set X} (hae : ∀ᵐ x ∂μ, x ∈ S) (q : ℕ → (X →ₛ X))
    (K : ℕ → X → X → ℝ) (L : X → X → ℝ) {g : X → ℝ} (hg : Integrable g μ)
    (hgn : ∀ x, 0 ≤ g x)
    (hB : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S, ‖K n (q n x) (q n y)‖ ≤ g x)
    (hL : ∀ x ∈ S, ∀ y ∈ S, Tendsto (fun n ↦ K n (q n x) (q n y)) atTop (𝓝 (L x y))) :
    Tendsto (fun n ↦ simpleFuncFredholmDet μ (q n) (K n)) atTop (𝓝 (gramFredholmDet μ L)) := by
  simp_rw [simpleFuncFredholmDet_eq_gramFredholmDet]
  exact tendsto_fredholmDet_of_rowEnvelope μ (fun n x y ↦ K n (q n x) (q n y)) L
    (Eventually.of_forall fun n ↦ measurable_simpleFuncKernelPullback (q n) (K n))
    hg hgn hae hB hL

/-- On a compact support, a continuous kernel is the Fredholm limit of the
weighted matrices associated with any pointwise-convergent partitions. -/
theorem tendsto_simpleFuncFredholmDet_of_compact {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ]
    {S : Set X} (hS : IsCompact S) (hae : ∀ᵐ x ∂μ, x ∈ S) (q : ℕ → (X →ₛ X))
    (hq : ∀ n x, x ∈ S → q n x ∈ S)
    (hlim : ∀ x ∈ S, Tendsto (fun n ↦ q n x) atTop (𝓝 x))
    (K : X → X → ℝ) (hK : ContinuousOn (Function.uncurry K) (S ×ˢ S)) :
    Tendsto (fun n ↦ simpleFuncFredholmDet μ (q n) K) atTop (𝓝 (gramFredholmDet μ K)) := by
  obtain ⟨C,hC⟩ := (hS.prod hS).exists_bound_of_continuousOn hK
  refine tendsto_simpleFuncFredholmDet_of_kernelLimit μ hae q (fun _ ↦ K) K
    (g := fun _ ↦ max C 0) (integrable_const _) (fun _ ↦ le_max_right _ _) ?_ ?_
  · exact Eventually.of_forall fun n x hx y hy ↦ by
      have h := hC (q n x,q n y) ⟨hq n x hx,hq n y hy⟩
      exact h.trans (le_max_left _ _)
  · intro x hx y hy
    have ht : Tendsto (fun n ↦ (q n x,q n y)) atTop (𝓝[(S ×ˢ S)] (x,y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hlim x hx).prodMk_nhds (hlim y hy),
        Eventually.of_forall fun n ↦ ⟨hq n x hx,hq n y hy⟩⟩
    exact (hK (x,y) ⟨hx,hy⟩).tendsto.comp ht

end HalfSpaceKPZ.Polymer
