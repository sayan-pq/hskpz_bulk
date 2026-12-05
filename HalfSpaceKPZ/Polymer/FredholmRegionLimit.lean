module

public import HalfSpaceKPZ.Polymer.FredholmRowEnvelope

/-! # Restriction limits of Fredholm regions -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def regionKernel {X : Type*} (A : Set X) (K : X → X → ℝ) (x y : X) : ℝ := by
  classical
  exact if x ∈ A then K x y else 0

private theorem measurable_regionKernel {X : Type*} [MeasurableSpace X] {A : Set X}
    (mA : MeasurableSet A) {K : X → X → ℝ} (mK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (regionKernel A K)) := by
  classical
  exact Measurable.ite (mA.preimage measurable_fst) mK measurable_const

private theorem regionKernel_norm_le {X : Type*} (A : Set X) (K : X → X → ℝ) (x y : X) :
    ‖regionKernel A K x y‖ ≤ ‖K x y‖ := by
  classical
  by_cases h : x ∈ A <;> simp [regionKernel,h]

private theorem fredholmTerm_restrict_eq_regionKernel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {A : Set X} (mA : MeasurableSet A) (K : X → X → ℝ) (n : ℕ) :
    fredholmTerm (μ.restrict A) K n = fredholmTerm μ (regionKernel A K) n := by
  classical
  let U : Set (Fin n → X) := univ.pi (fun _ => A)
  let D (x : Fin n → X) := (Matrix.of fun i j => K (x i) (x j)).det
  have hm : MeasurableSet U := MeasurableSet.univ_pi (fun _ => mA)
  unfold fredholmTerm
  rw [← Measure.restrict_pi_pi (μ := fun _ : Fin n => μ) (fun _ : Fin n => A),← integral_indicator hm]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change U.indicator D x = (Matrix.of fun i j => regionKernel A K (x i) (x j)).det
  by_cases hx : ∀ i, x i ∈ A
  · have hU : x ∈ U := by simpa [U,Set.mem_pi] using hx
    rw [indicator_of_mem hU]
    simp [D,regionKernel,hx]
  · have hU : x ∉ U := by simpa [U,Set.mem_pi] using hx
    rw [indicator_of_notMem hU]
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact (Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp [regionKernel,hi])).symm

/-- A moving observation region can be removed from a Fredholm limit
when its membership stabilizes pointwise under a common row envelope. -/
theorem tendsto_fredholmDet_restrict_of_eventually_mem_iff {X J : Type*} [MeasurableSpace X]
    {l : Filter J} [l.IsCountablyGenerated] (μ : Measure X) [SigmaFinite μ]
    (K : X → X → ℝ) (mK : Measurable (Function.uncurry K)) {g : X → ℝ}
    (hi : Integrable g μ) (hg : ∀ x, 0 ≤ g x) {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K x y‖ ≤ g x)
    (A : J → Set X) (mA : ∀ j, MeasurableSet (A j)) (B : Set X) (mB : MeasurableSet B)
    (hAB : ∀ x ∈ S, ∀ᶠ j in l, x ∈ A j ↔ x ∈ B) :
    Tendsto (fun j => gramFredholmDet (μ.restrict (A j)) K) l (𝓝 (gramFredholmDet (μ.restrict B) K)) := by
  have hEq (A : Set X) (mA : MeasurableSet A) :
      gramFredholmDet (μ.restrict A) K = gramFredholmDet μ (regionKernel A K) := by
    unfold gramFredholmDet
    exact tsum_congr (fredholmTerm_restrict_eq_regionKernel μ mA K)
  simp_rw [hEq _ (mA _),hEq B mB]
  apply tendsto_fredholmDet_of_rowEnvelope μ _ _
    (Eventually.of_forall fun j => measurable_regionKernel (mA j) mK) hi hg hS
    (Eventually.of_forall fun j x hx y hy => (regionKernel_norm_le (A j) K x y).trans (hK x hx y hy))
  intro x hx y _
  apply tendsto_const_nhds.congr'
  filter_upwards [hAB x hx] with j hj
  classical
  simp [regionKernel,hj]

/-- A measure-preserving change of the observation coordinates preserves
the Fredholm series after pulling back the kernel. -/
theorem gramFredholmDet_eq_of_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite ν] {f : X → Y}
    (hf : MeasurePreserving f μ ν) (K : Y → Y → ℝ) (mK : Measurable (Function.uncurry K)) :
    gramFredholmDet μ (fun x y => K (f x) (f y)) = gramFredholmDet ν K := by
  apply tsum_congr
  intro n
  unfold fredholmTerm
  congr 1
  have hp : MeasurePreserving (fun x : Fin n → X => fun i => f (x i))
      (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν) :=
    measurePreserving_pi _ _ (fun _ => hf)
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
    (measurable_fredholmKernelDet mK n).aestronglyMeasurable]

end HalfSpaceKPZ.Polymer
