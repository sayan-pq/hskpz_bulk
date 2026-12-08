import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Properness after restricting the base of a real-valued map
-/

namespace AggarwalHuang

open Set

theorem isProperMap_restrictPreimage_real {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : IsProperMap f) (S : Set ℝ) :
    IsProperMap (S.restrictPreimage f) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨hf.continuous.restrictPreimage, ?_⟩
  intro u y hy
  let v := u.map (Subtype.val : (f ⁻¹' S) → X)
  have hv : Filter.Tendsto f v (nhds (y : ℝ)) := by
    have h := continuous_subtype_val.continuousAt.tendsto.comp hy
    rw [show (v : Filter X) = Filter.map Subtype.val (u : Filter (f ⁻¹' S)) from Ultrafilter.coe_map _ _]
    exact Filter.tendsto_map' h
  obtain ⟨x, hxy, hx⟩ := hf.ultrafilter_le_nhds_of_tendsto hv
  let z : f ⁻¹' S := ⟨x, by
    change f x ∈ S
    rw [hxy]
    exact y.property⟩
  refine ⟨z, Subtype.ext hxy, ?_⟩
  exact Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr hx

theorem isLocalHomeomorph_restrictPreimage_of_open {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {V : Set X} {S : Set Y}
    (hCont : Continuous f) (hf : IsLocalHomeomorphOn f V) (hS : IsOpen S)
    (hSub : f ⁻¹' S ⊆ V) : IsLocalHomeomorph (S.restrictPreimage f) := by
  have hU : IsOpen (f ⁻¹' S) := hS.preimage hCont
  have hIncl : IsLocalHomeomorph (Subtype.val : (f ⁻¹' S) → X) :=
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hComp : IsLocalHomeomorph (f ∘ (Subtype.val : (f ⁻¹' S) → X)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hf.comp hIncl.isLocalHomeomorphOn (fun z _ => hSub z.prop))
  have hCod : IsLocalHomeomorph (Subtype.val : S → Y) :=
    hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hComp' : IsLocalHomeomorph ((Subtype.val : S → Y) ∘ S.restrictPreimage f) := hComp
  exact hComp'.of_comp hCod hCont.restrictPreimage

end AggarwalHuang
