import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Evenly covered neighborhoods from finitely many disjoint inverse charts

Closedness excludes additional sheets after shrinking the common base
neighborhood. Disjoint open chart sources identify the sheet index
locally constantly, giving the required actual product homeomorphism.
-/

namespace AggarwalHuang

open Set Filter Topology

noncomputable section

theorem isEvenlyCovered_of_finite_disjoint_charts
    {E X I : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace I]
    [Finite I] [DiscreteTopology I] {f : E → X} (hf : Continuous f) (hClosed : IsClosedMap f)
    (y : X) (e : I → OpenPartialHomeomorph E X)
    (hFun : ∀ i,EqOn (e i) f (e i).source)
    (hTarget : ∀ i,y ∈ (e i).target)
    (hFiber : f ⁻¹' {y} ⊆ ⋃ i,(e i).source)
    (hDisjoint : Pairwise (fun i j => Disjoint (e i).source (e j).source)) :
    IsEvenlyCovered f y I := by
  classical
  let U := ⋃ i,(e i).source
  let V := (⋂ i,(e i).target) ∩ (f '' Uᶜ)ᶜ
  have hU : IsOpen U := isOpen_iUnion fun i => (e i).open_source
  have hV : IsOpen V := (isOpen_iInter_of_finite fun i => (e i).open_target).inter
    (hClosed Uᶜ hU.isClosed_compl).isOpen_compl
  have hy : y ∈ V := by
    refine ⟨mem_iInter.mpr hTarget,?_⟩
    rintro ⟨z,hz,hzy⟩
    exact hz (hFiber (by simpa only [mem_preimage,mem_singleton_iff] using hzy))
  have hVTarget (q : V) (i : I) : (q:X) ∈ (e i).target := mem_iInter.mp q.property.1 i
  have hCover (p : f ⁻¹' V) : ∃ i,(p:E) ∈ (e i).source := by
    have hp : (p:E) ∈ U := by
      by_contra hp
      exact p.property.2 ⟨p,hp,rfl⟩
    exact mem_iUnion.mp hp
  let idx (p : f ⁻¹' V) : I := Classical.choose (hCover p)
  have hIdx (p : f ⁻¹' V) : (p:E) ∈ (e (idx p)).source := Classical.choose_spec (hCover p)
  have hIdxEq (p : f ⁻¹' V) {i : I} (hi : (p:E) ∈ (e i).source) : idx p=i := by
    by_contra hne
    exact Set.disjoint_left.mp (hDisjoint hne) (hIdx p) hi
  have hInvPoint (i : I) (q : V) : f ((e i).symm q)=q :=
    (hFun i ((e i).map_target (hVTarget q i))).symm.trans ((e i).right_inv (hVTarget q i))
  let toMap : (f ⁻¹' V) → V × I := fun p => (⟨f p,p.property⟩,idx p)
  let invMap : V × I → (f ⁻¹' V) := fun p =>
    ⟨(e p.2).symm p.1,by change f ((e p.2).symm p.1) ∈ V; rw [hInvPoint]; exact p.1.property⟩
  have hLeft : Function.LeftInverse invMap toMap := by
    intro p
    apply Subtype.ext
    change (e (idx p)).symm (f p)=p
    rw [←hFun (idx p) (hIdx p)]
    exact (e (idx p)).left_inv (hIdx p)
  have hRight : Function.RightInverse invMap toMap := by
    intro p
    apply Prod.ext
    · apply Subtype.ext
      exact hInvPoint p.2 p.1
    · exact hIdxEq (invMap p) ((e p.2).map_target (hVTarget p.1 p.2))
  have hIdxCont : Continuous idx := by
    rw [continuous_iff_continuousAt]
    intro p
    apply continuousAt_const.congr_of_eventuallyEq
    have hN : ∀ᶠ q : f ⁻¹' V in 𝓝 p,(q:E) ∈ (e (idx p)).source :=
      ((e (idx p)).open_source.preimage continuous_subtype_val).mem_nhds (hIdx p)
    exact hN.mono fun q hq => hIdxEq q hq
  have hTo : Continuous toMap :=
    (Continuous.subtype_mk (hf.comp continuous_subtype_val) _).prodMk hIdxCont
  have hInv : Continuous invMap := by
    apply Continuous.subtype_mk
    change Continuous (fun p : V × I => (e p.2).symm (p.1:X))
    rw [continuous_prod_of_discrete_right]
    intro i
    exact (e i).continuousOn_symm.comp_continuous continuous_subtype_val (fun q => hVTarget q i)
  exact ⟨inferInstance,V,hy,hV,hV.preimage hf,
    ⟨⟨toMap,invMap,hLeft,hRight⟩,hTo,hInv⟩,fun _ => rfl⟩

end
end AggarwalHuang
