module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Weak path convergence from an increasing compact exhaustion -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ

/-- Weak convergence of the restrictions to every member of an increasing
compact exhaustion implies weak convergence in the compact-open topology. -/
theorem tendsto_probabilityMeasure_continuousMap_of_restrict
    {D : Type*} [TopologicalSpace D] {K : ℕ → Set D} (hMono : Monotone K)
    (hEx : ∀ S : Set D, IsCompact S → ∃ d, S ⊆ K d)
    [OpensMeasurableSpace C(D,ℝ)]
    [∀ d : ℕ, BorelSpace C(K d,ℝ)]
    [∀ d : ℕ, HasOuterApproxClosed C(K d,ℝ)]
    {μ : ProbabilityMeasure C(D,ℝ)} {μs : ℕ → ProbabilityMeasure C(D,ℝ)}
    (h : ∀ d, Tendsto (fun n ↦ (μs n).map (ContinuousMap.restrict (K d)))
      atTop (𝓝 (μ.map (ContinuousMap.restrict (K d))))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  let P (d : ℕ) : C(D,ℝ) → C(K d,ℝ) := ContinuousMap.restrict (K d)
  have mP (d : ℕ) : Measurable (P d) :=
    (ContinuousMap.continuous_restrict _).measurable
  let V (d : ℕ) : Set C(K d,ℝ) :=
    ⋃ W : {W : Set C(K d,ℝ) // IsOpen W ∧ (P d) ⁻¹' W ⊆ U}, (W : Set _)
  let A (d : ℕ) := (P d) ⁻¹' V d
  have hV (d : ℕ) : IsOpen (V d) := isOpen_iUnion fun W ↦ W.prop.1
  have hSub (d : ℕ) : A d ⊆ U := by
    intro x hx
    obtain ⟨W,hW⟩ := mem_iUnion.mp hx
    exact W.prop.2 hW
  have hA : Monotone A := by
    intro d e hde x hx
    obtain ⟨W,hW⟩ := mem_iUnion.mp hx
    let E : C(K d,K e) := ⟨fun p ↦ ⟨p.val,hMono hde p.prop⟩,
      continuous_subtypeVal.subtype_mk _⟩
    let R (g : C(K e,ℝ)) := g.comp E
    have cR : Continuous R := ContinuousMap.continuous_precomp _
    have hR : R ∘ P e = P d := rfl
    let W' : {W : Set C(K e,ℝ) // IsOpen W ∧ (P e) ⁻¹' W ⊆ U} :=
      ⟨R ⁻¹' W, W.prop.1.preimage cR, by simpa only [← preimage_comp, hR] using W.prop.2⟩
    exact mem_iUnion.mpr ⟨W',hW⟩
  have he : (⋃ d, A d) = U := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨d,hd⟩ := mem_iUnion.mp hx
      exact hSub d hd
    · obtain ⟨F,hF,hData,hFSub⟩ := ContinuousMap.mem_nhds_iff.mp (hU.mem_nhds hx)
      have hD (p : F) := hData p.val.1 p.val.2 (by simpa only [Prod.eta] using p.property)
      have hKCompact : IsCompact (⋃ p : F, p.val.1) := by
        let := hF.fintype
        exact isCompact_iUnion fun p ↦ (hD p).1
      obtain ⟨d,hd⟩ := hEx _ hKCompact
      have hf (p : F) : p.val.1 ⊆ K d := (subset_iUnion (fun q : F ↦ q.val.1) p).trans hd
      let W : Set C(K d,ℝ) :=
        ⋂ p : F, {g | MapsTo g (Subtype.val ⁻¹' p.val.1) p.val.2}
      have hW : IsOpen W := by
        let := hF.fintype
        refine isOpen_iInter_of_finite fun p ↦ ContinuousMap.isOpen_setOfPred_mapsTo ?_ ((hD p).2.1)
        have hc : IsCompact p.val.1 := (hD p).1
        exact Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by simpa only [Subtype.range_coe] using hf p)
      have hU' : (P d) ⁻¹' W ⊆ U := by
        intro z hz
        apply hFSub
        intro T B hTB t ht
        exact (mem_iInter.mp hz ⟨(T,B),hTB⟩) (show (⟨t,hf ⟨(T,B),hTB⟩ ht⟩ : K d) ∈
          Subtype.val ⁻¹' T from ht)
      have hMem : P d x ∈ W :=
        mem_iInter.mpr fun p t ht ↦ (hD p).2.2 ht
      exact mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨⟨W,hW,hU'⟩,hMem⟩⟩
  rw [← he, hA.measure_iUnion]
  refine iSup_le fun d ↦ ?_
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h d) (hV d)
  have hMap (ν : ProbabilityMeasure C(D,ℝ)) : ((ν.map (P d)).toMeasure) (V d) = ν.toMeasure (A d) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (mP d) (hV d).measurableSet]
  change ((μ.map (P d)).toMeasure) (V d) ≤ atTop.liminf
    (fun n ↦ ((μs n).map (P d)).toMeasure (V d)) at hlim
  simp_rw [hMap] at hlim
  exact hlim.trans (liminf_le_liminf (Eventually.of_forall fun _ ↦ measure_mono (subset_iUnion A d)))

end HalfSpaceKPZ
