module

public import HalfSpaceKPZ.Polymer.CompactExtendedKernel

/-! # Transporting the compact extended kernel -/

noncomputable section

public section

open MeasureTheory Matrix

namespace HalfSpaceKPZ.Polymer

section

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
  (B : X → X → ℝ) (mB : Measurable (Function.uncurry B)) (k : ℕ)

include mB in
theorem measurable_propagationSum :
    Measurable (Function.uncurry (propagationSum μ B k)) := by
  change Measurable (fun p : X × X ↦ ∑ m ∈ Finset.range k, kernelPropagation μ B m p.1 p.2)
  exact Finset.measurable_sum (Finset.range k) fun m _ ↦ measurable_kernelPropagation μ B mB m

include mB in
theorem measurable_propagatedTerminal (G : ι → X → ℝ) (i : ι) (mG : Measurable (G i)) :
    Measurable (propagatedTerminal μ B k G i) :=
  mG.add (((measurable_propagationSum (μ := μ) B mB k).mul (mG.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable)

include mB in
theorem measurable_propagatedInitial (F : ι → X → ℝ) (i : ι) (mF : Measurable (F i)) :
    Measurable (propagatedInitial μ B k F i) := by
  have h : Measurable (fun p : X × X ↦ F i p.2 * propagationSum μ B k p.2 p.1) :=
    (mF.comp measurable_snd).mul ((measurable_propagationSum (μ := μ) B mB k).comp measurable_swap)
  exact mF.add h.stronglyMeasurable.integral_prod_right'.measurable

include mB in
theorem measurable_compactExtendedKernel [Fintype ι] [DecidableEq ι] (F G : ι → X → ℝ)
    (mF : ∀ i, Measurable (F i)) (mG : ∀ i, Measurable (G i)) :
    Measurable (Function.uncurry (compactExtendedKernel μ B k F G)) := by
  apply Measurable.sub _ (measurable_propagationSum (μ := μ) B mB k)
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  apply Measurable.mul ((measurable_propagatedTerminal (μ := μ) B mB k G i (mG i)).comp measurable_fst)
  exact Finset.measurable_sum _ fun j _ ↦
    ((measurable_propagatedInitial (μ := μ) B mB k F j (mF j)).comp measurable_snd).const_mul _

variable {f : Y → X} (hf : MeasurePreserving f ν μ)

omit [SigmaFinite ν] in
include mB hf in
private theorem propagationSum_comp (x y : Y) :
    propagationSum ν (fun a b ↦ B (f a) (f b)) k x y = propagationSum μ B k (f x) (f y) := by
  simp only [propagationSum, kernelPropagation_comp_of_measurePreserving hf B mB]

omit [SigmaFinite ν] in
include mB hf in
private theorem propagatedTerminal_comp (G : ι → X → ℝ) (i : ι) (mG : Measurable (G i)) (x : Y) :
    propagatedTerminal ν (fun a b ↦ B (f a) (f b)) k (fun j ↦ G j ∘ f) i x =
      propagatedTerminal μ B k G i (f x) := by
  simp only [propagatedTerminal, propagationSum_comp B mB k hf, Function.comp_apply]
  congr 1
  have h : Measurable (fun z ↦ propagationSum μ B k (f x) z * G i z) :=
    ((measurable_propagationSum (μ := μ) B mB k).comp (measurable_const.prodMk measurable_id)).mul mG
  exact ((integral_map (μ := ν) hf.measurable.aemeasurable h.aestronglyMeasurable).symm).trans
    (by rw [hf.map_eq])

omit [SigmaFinite ν] in
include mB hf in
private theorem propagatedInitial_comp (F : ι → X → ℝ) (i : ι) (mF : Measurable (F i)) (x : Y) :
    propagatedInitial ν (fun a b ↦ B (f a) (f b)) k (fun j ↦ F j ∘ f) i x =
      propagatedInitial μ B k F i (f x) := by
  simp only [propagatedInitial, propagationSum_comp B mB k hf, Function.comp_apply]
  congr 1
  have h : Measurable (fun z ↦ F i z * propagationSum μ B k z (f x)) :=
    mF.mul ((measurable_propagationSum (μ := μ) B mB k).comp (measurable_id.prodMk measurable_const))
  exact ((integral_map (μ := ν) hf.measurable.aemeasurable h.aestronglyMeasurable).symm).trans
    (by rw [hf.map_eq])

omit [SigmaFinite ν] in
include mB hf in
/-- The normalization and cut pairings are invariant under
measure-preserving transport of the endpoints and kernels. -/
theorem propagationPairing_comp_of_measurePreserving [SigmaFinite ν] (F G : ι → X → ℝ)
    (mF : ∀ i, Measurable (F i)) (mG : ∀ i, Measurable (G i)) :
    propagationPairing ν (fun a b ↦ B (f a) (f b)) k (fun j ↦ F j ∘ f) (fun j ↦ G j ∘ f) =
      propagationPairing μ B k F G := by
  ext i j
  simp only [propagationPairing, Matrix.of_apply, Function.comp_apply,
    propagatedTerminal_comp B mB k hf G j (mG j)]
  have h : Measurable (fun z ↦ F i z * propagatedTerminal μ B k G j z) :=
    (mF i).mul (measurable_propagatedTerminal (μ := μ) B mB k G j (mG j))
  exact ((integral_map (μ := ν) hf.measurable.aemeasurable h.aestronglyMeasurable).symm).trans
    (by rw [hf.map_eq])

include mB hf in
/-- The assembled extended kernel commutes with the same transport. -/
theorem compactExtendedKernel_comp_of_measurePreserving [Fintype ι] [DecidableEq ι]
    (F G : ι → X → ℝ) (mF : ∀ i, Measurable (F i)) (mG : ∀ i, Measurable (G i)) (x y : Y) :
    compactExtendedKernel ν (fun a b ↦ B (f a) (f b)) k (fun j ↦ F j ∘ f) (fun j ↦ G j ∘ f) x y =
      compactExtendedKernel μ B k F G (f x) (f y) := by
  unfold compactExtendedKernel
  simp only [propagatedTerminal_comp B mB k hf G _ (mG _),
    propagatedInitial_comp B mB k hf F _ (mF _), propagationPairing_comp_of_measurePreserving B mB k hf F G mF mG,
    propagationSum_comp B mB k hf]

end

end HalfSpaceKPZ.Polymer
