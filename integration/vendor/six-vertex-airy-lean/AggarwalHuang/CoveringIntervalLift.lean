import AggarwalHuang.ProperLocalHomeomorphCovering
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Global sections of coverings over real intervals

The genuine covering-space lifting theorem supplies the unique global
continuous section through a prescribed fiber point.  Convex real
intervals satisfy its simple-connectivity and local path-connectivity
requirements internally, including both open half-lines.
-/

namespace AggarwalHuang

open Set

noncomputable section

variable {E J : Type*} [TopologicalSpace E] [TopologicalSpace J] {f : E → J}

/-- A covering over a simply connected locally path-connected base
has a unique continuous global section through each prescribed fiber point. -/
theorem existsUnique_continuous_covering_section
    [SimplyConnectedSpace J] [LocallyPathConnectedSpace J]
    (hf : IsCoveringMap f) (j₀ : J) (e₀ : E) (he : f e₀=j₀) :
    ∃! s : C(J,E), s j₀=e₀ ∧ ∀ j,f (s j)=j := by
  obtain ⟨s,hs,hUnique⟩ := hf.existsUnique_continuousMap_lifts (ContinuousMap.id J) j₀ e₀ he
  refine ⟨s,⟨hs.1,fun j => congr_fun hs.2 j⟩,?_⟩
  intro s' hs'
  exact hUnique s' ⟨hs'.1,funext hs'.2⟩

/-- The interval hypotheses are proved from convexity, rather than
supplied as topological output assumptions. -/
theorem existsUnique_convexReal_covering_section {S : Set ℝ} (hS : Convex ℝ S)
    {f : E → S} (hf : IsCoveringMap f) (j₀ : S) (e₀ : E) (he : f e₀=j₀) :
    ∃! s : C(S,E),s j₀=e₀ ∧ ∀ j,f (s j)=j := by
  letI : ContractibleSpace S := hS.contractibleSpace ⟨j₀.val,j₀.property⟩
  letI : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  exact existsUnique_continuous_covering_section hf j₀ e₀ he

noncomputable def convexRealCoveringSection {S : Set ℝ} (hS : Convex ℝ S)
    {f : E → S} (hf : IsCoveringMap f) (j₀ : S) (e₀ : E) (he : f e₀=j₀) : C(S,E) :=
  (existsUnique_convexReal_covering_section hS hf j₀ e₀ he).choose

@[simp] theorem convexRealCoveringSection_at_base {S : Set ℝ} (hS : Convex ℝ S)
    {f : E → S} (hf : IsCoveringMap f) (j₀ : S) (e₀ : E) (he : f e₀=j₀) :
    convexRealCoveringSection hS hf j₀ e₀ he j₀=e₀ :=
  (existsUnique_convexReal_covering_section hS hf j₀ e₀ he).choose_spec.1.1

@[simp] theorem convexRealCoveringSection_right_inverse {S : Set ℝ} (hS : Convex ℝ S)
    {f : E → S} (hf : IsCoveringMap f) (j₀ : S) (e₀ : E) (he : f e₀=j₀) (j : S) :
    f (convexRealCoveringSection hS hf j₀ e₀ he j)=j :=
  (existsUnique_convexReal_covering_section hS hf j₀ e₀ he).choose_spec.1.2 j

theorem convexRealCoveringSection_injective {S : Set ℝ} (hS : Convex ℝ S)
    {f : E → S} (hf : IsCoveringMap f) (j₀ : S) (e₀ : E) (he : f e₀=j₀) :
    Function.Injective (convexRealCoveringSection hS hf j₀ e₀ he) := by
  intro j k hjk
  have h := congrArg f hjk
  simpa only [convexRealCoveringSection_right_inverse] using h

theorem convexRealCoveringSection_isOpenEmbedding {S : Set ℝ} (hS : Convex ℝ S)
    {f : E → S} (hf : IsCoveringMap f) (j₀ : S) (e₀ : E) (he : f e₀=j₀) :
    Topology.IsOpenEmbedding (convexRealCoveringSection hS hf j₀ e₀ he) := by
  have hComp : f ∘ convexRealCoveringSection hS hf j₀ e₀ he=id :=
    funext (convexRealCoveringSection_right_inverse hS hf j₀ e₀ he)
  apply hf.isLocalHomeomorph.isOpenEmbedding_of_comp
  · rw [hComp]
    exact Topology.IsOpenEmbedding.id
  · exact (convexRealCoveringSection hS hf j₀ e₀ he).continuous

theorem existsUnique_Ioi_covering_section {a : ℝ} {f : E → Ioi a}
    (hf : IsCoveringMap f) (j₀ : Ioi a) (e₀ : E) (he : f e₀=j₀) :
    ∃! s : C(Ioi a,E),s j₀=e₀ ∧ ∀ j,f (s j)=j :=
  existsUnique_convexReal_covering_section (convex_Ioi a) hf j₀ e₀ he

theorem existsUnique_Iio_covering_section {a : ℝ} {f : E → Iio a}
    (hf : IsCoveringMap f) (j₀ : Iio a) (e₀ : E) (he : f e₀=j₀) :
    ∃! s : C(Iio a,E),s j₀=e₀ ∧ ∀ j,f (s j)=j :=
  existsUnique_convexReal_covering_section (convex_Iio a) hf j₀ e₀ he

/-- Properness and actual local charts suffice to construct the
global section over a convex real interval. -/
theorem existsUnique_convexReal_section_of_proper_localHomeomorph [T2Space E]
    {S : Set ℝ} (hS : Convex ℝ S) {f : E → S}
    (hf : IsLocalHomeomorph f) (hp : IsProperMap f)
    (j₀ : S) (e₀ : E) (he : f e₀=j₀) :
    ∃! s : C(S,E),s j₀=e₀ ∧ ∀ j,f (s j)=j :=
  existsUnique_convexReal_covering_section hS (isCoveringMap_of_proper_localHomeomorph hf hp) j₀ e₀ he

end
end AggarwalHuang
