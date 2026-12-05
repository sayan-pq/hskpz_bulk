module

public import HalfSpaceKPZ.Probability.BrownianBridgeBlockResampling

/-! # Consecutive block resampling inside a fixed bridge band -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

/-- Retain the parent band's walls and add the other paths in its window. -/
@[expose] def brownianBridgeBandBlockParameters {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (r : BrownianBridgeBandParameters n l₀ u₀)
    (w : (Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) : BrownianBridgeBandParameters m (l+l₀) (u+u₀) :=
  (fun i ↦ r.1 (e (.inr i)), fun i ↦ r.2.1 (e (.inr i)),
    Fin.addCases (fun j ↦ w (.inr j)) r.2.2.1,
    Fin.addCases (fun j ↦ w (.inl j)) r.2.2.2)

theorem measurable_brownianBridgeBandBlockParameters {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) :
    Measurable (fun (rw : BrownianBridgeBandParameters n l₀ u₀ ×
      ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ))) ↦ brownianBridgeBandBlockParameters e rw.1 rw.2) := by
  refine (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst.fst).prodMk
    ((Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst.snd.fst).prodMk ?_)
  refine (Measurable.of_eval fun j ↦ ?_).prodMk (Measurable.of_eval fun j ↦ ?_)
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa [brownianBridgeBandBlockParameters,Function.comp_def] using (measurable_pi_apply (Sum.inr i)).comp
        (measurable_snd : Measurable (Prod.snd : BrownianBridgeBandParameters n l₀ u₀ ×
          ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) → _))
    · simpa [brownianBridgeBandBlockParameters,Function.comp_def] using (measurable_pi_apply i).comp
          (measurable_fst.snd.snd.fst : Measurable (fun rw :
            BrownianBridgeBandParameters n l₀ u₀ × ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) ↦ rw.1.2.2.1))
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa [brownianBridgeBandBlockParameters,Function.comp_def] using (measurable_pi_apply (Sum.inl i)).comp
        (measurable_snd : Measurable (Prod.snd : BrownianBridgeBandParameters n l₀ u₀ ×
          ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) → _))
    · simpa [brownianBridgeBandBlockParameters,Function.comp_def] using (measurable_pi_apply i).comp
          (measurable_fst.snd.snd.snd : Measurable (fun rw :
            BrownianBridgeBandParameters n l₀ u₀ × ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) ↦ rw.1.2.2.2))

/-- The remaining paths and fixed outer walls determine the inner block kernel. -/
def brownianBridgeBandBlockKernel {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (BrownianBridgeBandParameters n l₀ u₀ × ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)))
      (BrownianBridgeFamily m) :=
  (brownianAvoidingBridgeFamilyKernel σ hT).comap
    (fun rw ↦ brownianBridgeBandBlockParameters e rw.1 rw.2)
    (measurable_brownianBridgeBandBlockParameters e)

theorem brownianBridgeBandBlockKernel_apply {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (r : BrownianBridgeBandParameters n l₀ u₀)
    (w : (Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    brownianBridgeBandBlockKernel e σ hT (r,w) =
      brownianAvoidingBridgeFamilyKernel σ hT (brownianBridgeBandBlockParameters e r w) := by
  rw [brownianBridgeBandBlockKernel,Kernel.comap_apply]

instance {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (brownianBridgeBandBlockKernel (l₀ := l₀) (u₀ := u₀) e σ hT) := by
  unfold brownianBridgeBandBlockKernel
  infer_instance

private theorem brownianBridgeBand_section_eq {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (he : StrictMono (fun i : Fin m ↦ e (.inr i)))
    (hu : ∀ (i : Fin u) (j : Fin m), e (.inl (.inl i)) < e (.inr j))
    (hl : ∀ (i : Fin l) (j : Fin m), e (.inr j) < e (.inl (.inr i)))
    (T : ℝ≥0) (r : BrownianBridgeBandParameters n l₀ u₀)
    (w : (Fin u ⊕ Fin l) → C(ℝ≥0,ℝ))
    (hw : ∃ p₀ : BrownianBridgeFamily m, (brownianBridgeBlockCoordinates e).symm (w,p₀) ∈
      brownianBridgeBandEvent T r.2.2.1 r.2.2.2) :
    {p : BrownianBridgeFamily m | (brownianBridgeBlockCoordinates e).symm (w,p) ∈
      brownianBridgeBandEvent T r.2.2.1 r.2.2.2} =
      brownianBridgeBandEvent T (brownianBridgeBandBlockParameters e r w).2.2.1
        (brownianBridgeBandBlockParameters e r w).2.2.2 := by
  obtain ⟨p₀,hp₀⟩ := hw
  let f := brownianBridgeBlockCoordinates e
  have hW : ∀ i j : Fin u ⊕ Fin l, e (.inl i) < e (.inl j) → ∀ t ≤ T, w j t < w i t := by
    intro i j hij t ht
    simpa only [f,brownianBridgeBlockCoordinates_symm_exterior] using hp₀.1 _ _ hij t ht
  have hOrder := brownianOrderedBridge_section_eq_band e he hu hl T w hW
  ext p
  change f.symm (w,p) ∈ brownianBridgeBandEvent T r.2.2.1 r.2.2.2 ↔ _
  constructor
  · intro hp
    have hp' : p ∈ brownianBridgeBandEvent T (fun j ↦ w (.inr j)) (fun j ↦ w (.inl j)) := by
      rw [← hOrder]
      exact fun t ht _ _ hij ↦ hp.1 _ _ hij t ht
    refine ⟨hp'.1,fun i j ↦ ?_,fun i j ↦ ?_⟩
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · simpa [brownianBridgeBandBlockParameters] using hp'.2.1 i j
      · simpa [brownianBridgeBandBlockParameters,f,brownianBridgeBlockCoordinates_symm_interior] using
          hp.2.1 (e (.inr i)) j
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · simpa [brownianBridgeBandBlockParameters] using hp'.2.2 i j
      · simpa [brownianBridgeBandBlockParameters,f,brownianBridgeBlockCoordinates_symm_interior] using
          hp.2.2 (e (.inr i)) j
  · intro hp
    have hp' : p ∈ brownianBridgeBandEvent T (fun j ↦ w (.inr j)) (fun j ↦ w (.inl j)) := by
      refine ⟨hp.1,fun i j ↦ ?_,fun i j ↦ ?_⟩
      · simpa [brownianBridgeBandBlockParameters] using hp.2.1 i (Fin.castAdd l₀ j)
      · simpa [brownianBridgeBandBlockParameters] using hp.2.2 i (Fin.castAdd u₀ j)
    rw [← hOrder] at hp'
    refine ⟨fun i j hij t ht ↦ hp' t ht hij,fun i j ↦ ?_,fun i j ↦ ?_⟩
    · obtain ⟨i,rfl⟩ := e.surjective i
      rcases i with i | i
      · simpa [f,brownianBridgeBlockCoordinates_symm_exterior] using hp₀.2.1 (e (.inl i)) j
      · simpa [brownianBridgeBandBlockParameters,f,brownianBridgeBlockCoordinates_symm_interior] using
          hp.2.1 i (Fin.natAdd l j)
    · obtain ⟨i,rfl⟩ := e.surjective i
      rcases i with i | i
      · simpa [f,brownianBridgeBlockCoordinates_symm_exterior] using hp₀.2.2 (e (.inl i)) j
      · simpa [brownianBridgeBandBlockParameters,f,brownianBridgeBlockCoordinates_symm_interior] using
          hp.2.2 i (Fin.natAdd u j)

/-- An accepted bridge band can be resampled at any consecutive subblock.
The remaining paths are conditioned on alongside the fixed parent data. -/
theorem brownianAvoidingBridgeFamilyKernel_block_resampling {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (he : StrictMono (fun i : Fin m ↦ e (.inr i)))
    (hu : ∀ (i : Fin u) (j : Fin m), e (.inl (.inl i)) < e (.inr j))
    (hl : ∀ (i : Fin l) (j : Fin m), e (.inr j) < e (.inl (.inr i)))
    (r : BrownianBridgeBandParameters n l₀ u₀) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hpos : brownianBridgeFamilyReferenceKernel σ hT r
      (brownianBridgeBandEvent T r.2.2.1 r.2.2.2) ≠ 0) :
    let ρ := (brownianAvoidingBridgeFamilyKernel σ hT r).map (brownianBridgeBlockCoordinates e)
    ρ = ρ.fst ⊗ₘ Kernel.sectR (brownianBridgeBandBlockKernel e σ hT) r := by
  let μ (i : Fin n) := scaledBrownianBridgeReferenceMeasure σ T (r.1 i) (r.2.1 i)
  let μO := Measure.pi (fun i ↦ μ (e (.inl i)))
  let μI := Measure.pi (fun i ↦ μ (e (.inr i)))
  let A : Set (BrownianBridgeFamily n) := brownianBridgeBandEvent T r.2.2.1 r.2.2.2
  let f := brownianBridgeBlockCoordinates e
  let A' := f.symm ⁻¹' A
  let K := Kernel.sectR (brownianBridgeBandBlockKernel e σ hT) r
  have mA : MeasurableSet A := measurableSet_brownianBridgeBandEvent T _ _
  have mA' : MeasurableSet A' := f.symm.measurable mA
  have hM : MeasurePreserving f (Measure.pi μ) (μO.prod μI) :=
    measurePreserving_brownianBridgeBlockCoordinates e μ
  have hRoll : (((Measure.pi μ) A)⁻¹ • (Measure.pi μ).restrict A).map f =
      (((μO.prod μI) A')⁻¹ • (μO.prod μI).restrict A') := by
    rw [Measure.map_smul _ hM.measurable.aemeasurable]
    have hS : f ⁻¹' A' = A := by
      unfold A'
      rw [← preimage_comp,f.symm_comp_self,preimage_id]
    have hm := congrArg (fun ν : Measure _ ↦ ν A') hM.map_eq
    rw [Measure.map_apply hM.measurable mA'] at hm
    rw [← hS,← Measure.restrict_map hM.measurable mA',hM.map_eq,hm]
  have hFull : brownianAvoidingBridgeFamilyKernel σ hT r = ((Measure.pi μ) A)⁻¹ • (Measure.pi μ).restrict A := by
    change brownianAvoidingBridgeFamilyLaw σ hT r = _
    unfold brownianAvoidingBridgeFamilyLaw
    rw [ite_eq_right hpos,brownianBridgeFamilyReferenceKernel_apply_pi]
  change (brownianAvoidingBridgeFamilyKernel σ hT r).map f =
    ((brownianAvoidingBridgeFamilyKernel σ hT r).map f).fst ⊗ₘ K
  rw [hFull,hRoll]
  apply normalized_prod_restrict_eq_fst_compProd_of_normalized_sections μO μI mA' K
  intro w hw
  have hNon : (Prod.mk w ⁻¹' A').Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at hw
    exact hw rfl
  have hSec : Prod.mk w ⁻¹' A' = brownianBridgeBandEvent T
      (brownianBridgeBandBlockParameters e r w).2.2.1 (brownianBridgeBandBlockParameters e r w).2.2.2 :=
    brownianBridgeBand_section_eq e he hu hl T r w hNon
  have hRef : brownianBridgeFamilyReferenceKernel σ hT (brownianBridgeBandBlockParameters e r w) = μI :=
    brownianBridgeFamilyReferenceKernel_apply_pi σ hT _
  change brownianAvoidingBridgeFamilyLaw σ hT (brownianBridgeBandBlockParameters e r w) = _
  rw [hSec] at hw ⊢
  unfold brownianAvoidingBridgeFamilyLaw
  rw [hRef]
  exact ite_eq_right hw

/-- The consecutive block resampling identity remains valid when all
parent-band parameters are determined by an outer observation. -/
theorem brownianAvoidingBridgeFamilyKernel_nested_block_resampling {X : Type*}
    [MeasurableSpace X] (ν : Measure X) [SFinite ν] {n u l m l₀ u₀ : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (he : StrictMono (fun i : Fin m ↦ e (.inr i)))
    (hu : ∀ (i : Fin u) (j : Fin m), e (.inl (.inl i)) < e (.inr j))
    (hl : ∀ (i : Fin l) (j : Fin m), e (.inr j) < e (.inl (.inr i)))
    (r : X → BrownianBridgeBandParameters n l₀ u₀) (mr : Measurable r)
    (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hpos : ∀ᵐ x ∂ν, brownianBridgeFamilyReferenceKernel σ hT (r x)
      (brownianBridgeBandEvent T (r x).2.2.1 (r x).2.2.2) ≠ 0) :
    let parent := (brownianAvoidingBridgeFamilyKernel σ hT).comap r mr
    let child := (brownianBridgeBandBlockKernel e σ hT).comap (Prod.map r id) (mr.prodMap measurable_id)
    let ρ := (ν ⊗ₘ parent).map (fun p ↦ ((p.1,fun i ↦ p.2 (e (.inl i))),fun i ↦ p.2 (e (.inr i))))
    ρ = ρ.fst ⊗ₘ child := by
  let f := brownianBridgeBlockCoordinates e
  let parent := (brownianAvoidingBridgeFamilyKernel σ hT).comap r mr
  let child := (brownianBridgeBandBlockKernel e σ hT).comap (Prod.map r id) (mr.prodMap measurable_id)
  let G := parent.map f
  have hG : ∀ᵐ x ∂ν, G x = (G x).fst ⊗ₘ Kernel.sectR child x := by
    filter_upwards [hpos] with x hx
    rw [Kernel.map_apply _ f.measurable,Kernel.comap_apply]
    have hK : Kernel.sectR child x = Kernel.sectR (brownianBridgeBandBlockKernel e σ hT) (r x) := by
      ext w S mS
      rfl
    rw [hK]
    exact brownianAvoidingBridgeFamilyKernel_block_resampling e he hu hl (r x) σ hT hx
  have hMap : ν ⊗ₘ G = (ν ⊗ₘ parent).map (Prod.map id f) := by
    ext S mS
    rw [Measure.compProd_apply mS, Measure.map_apply (measurable_id.prodMap f.measurable) mS,
      Measure.compProd_apply (mS.preimage (measurable_id.prodMap f.measurable))]
    apply lintegral_congr fun x ↦ ?_
    rw [Kernel.map_apply' _ f.measurable _ (measurable_prodMk_left mS)]
    rfl
  have h := compProd_assoc_of_ae_fiber_sections ν G child hG
  dsimp only at h
  rw [hMap, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap f.measurable)] at h
  exact h

end HalfSpaceKPZ
