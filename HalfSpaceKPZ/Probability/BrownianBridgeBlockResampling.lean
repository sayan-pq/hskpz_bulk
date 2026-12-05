module

public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeKernel
public import HalfSpaceKPZ.Probability.ConditionedProductSections

/-! # Exact block resampling in an ordered bridge window -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

/-- The reference law of one independently pinned scaled Brownian bridge. -/
@[expose] def scaledBrownianBridgeReferenceMeasure (σ : ℝ) (T : ℝ≥0) (x y : ℝ) : Measure C(ℝ≥0,ℝ) :=
  brownianPathLaw.map (scaledBrownianBridgePath σ T x y)

instance (σ : ℝ) (T : ℝ≥0) (x y : ℝ) : IsProbabilityMeasure
    (scaledBrownianBridgeReferenceMeasure σ T x y) := by
  have hm : Measurable (scaledBrownianBridgePath σ T x y) :=
    (measurable_brownianBridgePath T (x/σ) (y/σ)).const_smul σ
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- The reference kernel has a product of independently pinned
coordinate bridge laws at every parameter. -/
theorem brownianBridgeFamilyReferenceKernel_apply_pi {n l u : ℕ} (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeBandParameters n l u) : brownianBridgeFamilyReferenceKernel σ hT p =
      Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (p.1 i) (p.2.1 i)) := by
  rw [brownianBridgeFamilyReferenceKernel_apply σ hT p]
  exact Measure.pi_map_pi (f := fun i ↦ scaledBrownianBridgePath σ T (p.1 i) (p.2.1 i))
    (fun i ↦ ((measurable_brownianBridgePath T (p.1 i/σ) (p.2.1 i/σ)).const_smul σ).aemeasurable)

/-- The first coordinate is the collection of all exterior paths, with
upper paths first, and the second coordinate is the selected block. -/
@[expose] def brownianBridgeBlockCoordinates {n u l m : ℕ} (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) :
    BrownianBridgeFamily n ≃ᵐ (((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) × BrownianBridgeFamily m) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ C(ℝ≥0,ℝ)) e).symm.trans (MeasurableEquiv.sumPiEquivProdPi _)

theorem brownianBridgeBlockCoordinates_apply {n u l m : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (p : BrownianBridgeFamily n) :
    brownianBridgeBlockCoordinates e p = (fun i ↦ p (e (.inl i)),fun i ↦ p (e (.inr i))) := rfl

theorem brownianBridgeBlockCoordinates_symm_exterior {n u l m : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (p : ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) × BrownianBridgeFamily m)
    (i : Fin u ⊕ Fin l) : (brownianBridgeBlockCoordinates e).symm p (e (.inl i)) = p.1 i := by
  have h := congrArg (fun q : ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) × BrownianBridgeFamily m ↦ q.1 i)
    ((brownianBridgeBlockCoordinates e).apply_symm_apply p)
  simpa only [brownianBridgeBlockCoordinates_apply] using h

theorem brownianBridgeBlockCoordinates_symm_interior {n u l m : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (p : ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) × BrownianBridgeFamily m)
    (i : Fin m) : (brownianBridgeBlockCoordinates e).symm p (e (.inr i)) = p.2 i := by
  have h := congrArg (fun q : ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) × BrownianBridgeFamily m ↦ q.2 i)
    ((brownianBridgeBlockCoordinates e).apply_symm_apply p)
  simpa only [brownianBridgeBlockCoordinates_apply] using h

theorem measurePreserving_brownianBridgeBlockCoordinates {n u l m : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (μ : Fin n → Measure C(ℝ≥0,ℝ)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (brownianBridgeBlockCoordinates e) (Measure.pi μ)
      ((Measure.pi fun i ↦ μ (e (.inl i))).prod (Measure.pi fun i ↦ μ (e (.inr i)))) :=
  (measurePreserving_sumPiEquivProdPi (fun i ↦ μ (e i))).comp (measurePreserving_piCongrLeft μ e).symm

/-- The state after a consecutive block is selected: interior endpoints
are fixed and the exterior paths supply the lower and upper walls. -/
@[expose] def brownianBridgeBlockParameters {n u l m : ℕ} (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (a b : Fin n → ℝ) (w : (Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) : BrownianBridgeBandParameters m l u :=
  (fun i ↦ a (e (.inr i)), fun i ↦ b (e (.inr i)), fun j ↦ w (.inr j), fun j ↦ w (.inl j))

theorem measurable_brownianBridgeBlockParameters {n u l m : ℕ} (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (a b : Fin n → ℝ) : Measurable (brownianBridgeBlockParameters e a b) :=
  measurable_const.prodMk (measurable_const.prodMk
    ((Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)))

/-- The block kernel resamples from independent bridges with those
endpoints, conditioned to avoid one another and all exterior paths. -/
def brownianBridgeBlockKernel {n u l m : ℕ} (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (a b : Fin n → ℝ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel ((Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) (BrownianBridgeFamily m) :=
  (brownianAvoidingBridgeFamilyKernel σ hT).comap (brownianBridgeBlockParameters e a b)
    (measurable_brownianBridgeBlockParameters e a b)

instance {n u l m : ℕ} (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n) (a b : Fin n → ℝ)
    (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (brownianBridgeBlockKernel e a b σ hT) := by
  unfold brownianBridgeBlockKernel
  infer_instance

theorem brownianBridgeBlockKernel_apply {n u l m : ℕ} (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (a b : Fin n → ℝ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (w : (Fin u ⊕ Fin l) → C(ℝ≥0,ℝ)) :
    brownianBridgeBlockKernel e a b σ hT w =
      brownianAvoidingBridgeFamilyKernel σ hT (brownianBridgeBlockParameters e a b w) := by
  rw [brownianBridgeBlockKernel,Kernel.comap_apply]

theorem brownianOrderedBridge_section_eq_band {n u l m : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (he : StrictMono (fun i : Fin m ↦ e (.inr i)))
    (hu : ∀ (i : Fin u) (j : Fin m), e (.inl (.inl i)) < e (.inr j))
    (hl : ∀ (i : Fin l) (j : Fin m), e (.inr j) < e (.inl (.inr i)))
    (T : ℝ≥0) (w : (Fin u ⊕ Fin l) → C(ℝ≥0,ℝ))
    (hW : ∀ i j : Fin u ⊕ Fin l, e (.inl i) < e (.inl j) → ∀ t ≤ T, w j t < w i t) :
    {p : BrownianBridgeFamily m | ∀ t ≤ T,
      StrictAnti (fun i ↦ (brownianBridgeBlockCoordinates e).symm (w,p) i t)} =
        brownianBridgeBandEvent T (fun j ↦ w (.inr j)) (fun j ↦ w (.inl j)) := by
  ext p
  constructor
  · intro hp
    refine ⟨fun i j hij t ht ↦ ?_,fun i j t ht ↦ ?_,fun i j t ht ↦ ?_⟩
    · have h := hp t ht (he hij)
      simpa only [brownianBridgeBlockCoordinates_symm_interior] using h
    · have h := hp t ht (hl j i)
      simpa only [brownianBridgeBlockCoordinates_symm_interior,brownianBridgeBlockCoordinates_symm_exterior] using h
    · have h := hp t ht (hu j i)
      simpa only [brownianBridgeBlockCoordinates_symm_interior,brownianBridgeBlockCoordinates_symm_exterior] using h
  · rintro ⟨h₁,h₂,h₃⟩ t ht a b hab
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    rcases i with i | i <;> rcases j with j | j
    · simpa only [brownianBridgeBlockCoordinates_symm_exterior] using hW i j hab t ht
    · rcases i with i | i
      · simpa only [brownianBridgeBlockCoordinates_symm_interior,brownianBridgeBlockCoordinates_symm_exterior]
          using h₃ j i t ht
      · exact (not_lt_of_gt (hl i j) hab).elim
    · rcases j with j | j
      · exact (not_lt_of_gt (hu j i) hab).elim
      · simpa only [brownianBridgeBlockCoordinates_symm_interior,brownianBridgeBlockCoordinates_symm_exterior]
          using h₂ i j t ht
    · simpa only [brownianBridgeBlockCoordinates_symm_interior] using h₁ i j (he.lt_iff_lt.mp hab) t ht

/-- If a full bridge window is distributed as the independent bridge
reference conditioned on strict ordering, its conditional block law is
the normalized bridge kernel with exterior paths as walls. -/
theorem orderedBrownianBridgeWindow_block_resampling {n u l m : ℕ}
    (e : (Fin u ⊕ Fin l) ⊕ Fin m ≃ Fin n)
    (he : StrictMono (fun i : Fin m ↦ e (.inr i)))
    (hu : ∀ (i : Fin u) (j : Fin m), e (.inl (.inl i)) < e (.inr j))
    (hl : ∀ (i : Fin l) (j : Fin m), e (.inr j) < e (.inl (.inr i)))
    (a b : Fin n → ℝ) (σ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    let μ := Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (a i) (b i))
    let A : Set (BrownianBridgeFamily n) := {w | ∀ t ≤ T, StrictAnti (fun i ↦ w i t)}
    let ρ := ((μ A)⁻¹ • μ.restrict A).map (brownianBridgeBlockCoordinates e)
    ρ = ρ.fst ⊗ₘ brownianBridgeBlockKernel e a b σ hT := by
  let μ (i : Fin n) := scaledBrownianBridgeReferenceMeasure σ T (a i) (b i)
  let μO := Measure.pi (fun i ↦ μ (e (.inl i)))
  let μI := Measure.pi (fun i ↦ μ (e (.inr i)))
  let A : Set (BrownianBridgeFamily n) := {w | ∀ t ≤ T, StrictAnti (fun i ↦ w i t)}
  let f := brownianBridgeBlockCoordinates e
  let A' := f.symm ⁻¹' A
  let K := brownianBridgeBlockKernel e a b σ hT
  have mA : MeasurableSet A := by
    have hEq : A = brownianBridgeBandEvent T (Fin.elim0 : BrownianBridgeFamily 0) (Fin.elim0 : BrownianBridgeFamily 0) := by
      ext p
      refine ⟨fun hp ↦ ⟨fun i j hij t ht ↦ hp t ht hij,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩,
        fun h t ht i j hij ↦ h.1 i j hij t ht⟩
    rw [hEq]
    exact measurableSet_brownianBridgeBandEvent T _ _
  have mA' : MeasurableSet A' := f.symm.measurable mA
  have hM : MeasurePreserving f (Measure.pi μ) (μO.prod μI) := measurePreserving_brownianBridgeBlockCoordinates e μ
  have hRoll : (((Measure.pi μ) A)⁻¹ • (Measure.pi μ).restrict A).map f =
      (((μO.prod μI) A')⁻¹ • (μO.prod μI).restrict A') := by
    rw [Measure.map_smul _ hM.measurable.aemeasurable]
    have hS : f ⁻¹' A' = A := by
      unfold A'
      rw [← preimage_comp,f.symm_comp_self,preimage_id]
    have hm := congrArg (fun ν : Measure _ ↦ ν A') hM.map_eq
    rw [Measure.map_apply hM.measurable mA'] at hm
    rw [← hS,← Measure.restrict_map hM.measurable mA',hM.map_eq,hm]
  let ρ := (((Measure.pi μ) A)⁻¹ • (Measure.pi μ).restrict A).map f
  change ρ = ρ.fst ⊗ₘ K
  unfold ρ
  rw [hRoll]
  apply normalized_prod_restrict_eq_fst_compProd_of_normalized_sections μO μI mA' K
  intro w hw
  have hW : ∀ i j : Fin u ⊕ Fin l, e (.inl i) < e (.inl j) → ∀ t ≤ T, w j t < w i t := by
    have hNon : (Prod.mk w ⁻¹' A').Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at hw
      exact hw rfl
    obtain ⟨p,hp⟩ := hNon
    intro i j hij t ht
    have h : (f.symm (w,p)) (e (.inl j)) t < (f.symm (w,p)) (e (.inl i)) t := hp t ht hij
    simpa only [f,brownianBridgeBlockCoordinates_symm_exterior] using h
  have hSec : Prod.mk w ⁻¹' A' = brownianBridgeBandEvent T (fun j ↦ w (.inr j)) (fun j ↦ w (.inl j)) :=
    brownianOrderedBridge_section_eq_band e he hu hl T w hW
  have hRef : brownianBridgeFamilyReferenceKernel σ hT (brownianBridgeBlockParameters e a b w) = μI :=
    brownianBridgeFamilyReferenceKernel_apply_pi σ hT _
  change brownianAvoidingBridgeFamilyLaw σ hT (brownianBridgeBlockParameters e a b w) = _
  rw [hSec] at hw ⊢
  unfold brownianAvoidingBridgeFamilyLaw
  rw [hRef]
  exact ite_eq_right hw

/-- Among ordered exterior paths it suffices to retain any walls
that dominate all other constraints on their respective sides. -/
theorem brownianBridgeBandEvent_eq_dominant_walls {n l u l' u' : ℕ} (T : ℝ≥0)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u)
    (L : Fin l' → Fin l) (U : Fin u' → Fin u)
    (hL : ∀ j, ∃ k, ∀ t ≤ T, lower j t ≤ lower (L k) t)
    (hU : ∀ j, ∃ k, ∀ t ≤ T, upper (U k) t ≤ upper j t) :
    (brownianBridgeBandEvent T lower upper : Set (BrownianBridgeFamily n)) =
      brownianBridgeBandEvent T (lower ∘ L) (upper ∘ U) := by
  ext p
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁,fun i j ↦ h₂ i (L j),fun i j ↦ h₃ i (U j)⟩
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨h₁,fun i j t ht ↦ ?_,fun i j t ht ↦ ?_⟩
    · obtain ⟨k,hk⟩ := hL j
      exact (hk t ht).trans_lt (h₂ i k t ht)
    · obtain ⟨k,hk⟩ := hU j
      exact (h₃ i k t ht).trans_le (hk t ht)

/-- Replacing exterior barriers by dominating members of their families
does not change the normalized bridge law. -/
theorem brownianAvoidingBridgeFamilyKernel_eq_dominant_walls {n l u l' u' : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (a b : Fin n → ℝ)
    (lower : BrownianBridgeFamily l) (upper : BrownianBridgeFamily u)
    (L : Fin l' → Fin l) (U : Fin u' → Fin u)
    (hL : ∀ j, ∃ k, ∀ t ≤ T, lower j t ≤ lower (L k) t)
    (hU : ∀ j, ∃ k, ∀ t ≤ T, upper (U k) t ≤ upper j t) :
    brownianAvoidingBridgeFamilyKernel σ hT (a,b,lower,upper) =
      brownianAvoidingBridgeFamilyKernel σ hT (a,b,lower ∘ L,upper ∘ U) := by
  change brownianAvoidingBridgeFamilyLaw σ hT _ = brownianAvoidingBridgeFamilyLaw σ hT _
  unfold brownianAvoidingBridgeFamilyLaw
  simp only [brownianBridgeFamilyReferenceKernel_apply_pi]
  rw [brownianBridgeBandEvent_eq_dominant_walls T lower upper L U hL hU]

/-- Only wall evaluations inside the resampling interval affect the
normalized law. -/
theorem brownianAvoidingBridgeFamilyKernel_eq_of_walls_eqOn {n l u : ℕ} (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (a b : Fin n → ℝ)
    (lower lower' : BrownianBridgeFamily l) (upper upper' : BrownianBridgeFamily u)
    (hL : ∀ j, EqOn (lower j) (lower' j) (Iic T))
    (hU : ∀ j, EqOn (upper j) (upper' j) (Iic T)) :
    brownianAvoidingBridgeFamilyKernel σ hT (a,b,lower,upper) =
      brownianAvoidingBridgeFamilyKernel σ hT (a,b,lower',upper') := by
  have hA : (brownianBridgeBandEvent T lower upper : Set (BrownianBridgeFamily n)) =
      brownianBridgeBandEvent T lower' upper' := by
    ext p
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨h₁,fun i j t ht ↦ (hL j ht) ▸ h₂ i j t ht,fun i j t ht ↦ (hU j ht) ▸ h₃ i j t ht⟩
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨h₁,fun i j t ht ↦ (hL j ht).symm ▸ h₂ i j t ht,
        fun i j t ht ↦ (hU j ht).symm ▸ h₃ i j t ht⟩
  change brownianAvoidingBridgeFamilyLaw σ hT _ = brownianAvoidingBridgeFamilyLaw σ hT _
  unfold brownianAvoidingBridgeFamilyLaw
  simp only [brownianBridgeFamilyReferenceKernel_apply_pi,hA]

end HalfSpaceKPZ
