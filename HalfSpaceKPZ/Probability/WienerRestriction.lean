module

public import HalfSpaceKPZ.Probability.OrderedWiener
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Locality of the ordered multiple Wiener integral -/

noncomputable section

public section

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ

/-- The restriction of a noise sample to tests supported in a fixed set. -/
@[expose] def noiseRestriction (A : Set (ℝ × ℝ)) (ω : NoiseTests → ℝ)
    (f : SupportedTests A) : ℝ :=
  ω f.val

theorem measurable_noiseRestriction (A : Set (ℝ × ℝ)) : Measurable (noiseRestriction A) :=
  Measurable.of_eval fun f ↦ measurable_pi_apply f.val

/-- The law of the supported noise coordinates. -/
@[expose] def restrictedNoiseLaw (A : Set (ℝ × ℝ)) : Measure (SupportedTests A → ℝ) :=
  whiteNoiseLaw.map (noiseRestriction A)

instance (A : Set (ℝ × ℝ)) : IsProbabilityMeasure (restrictedNoiseLaw A) :=
  inferInstanceAs (IsProbabilityMeasure (whiteNoiseLaw.map (noiseRestriction A)))

theorem measurePreserving_noiseRestriction (A : Set (ℝ × ℝ)) :
    MeasurePreserving (noiseRestriction A) whiteNoiseLaw (restrictedNoiseLaw A) :=
  ⟨measurable_noiseRestriction A, rfl⟩

/-- Embed random variables of the restricted noise into random variables of the
common noise. -/
def liftRestrictedNoise (A : Set (ℝ × ℝ)) : Lp ℝ 2 (restrictedNoiseLaw A) →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  Lp.compMeasurePreservingₗᵢ ℝ (noiseRestriction A) (measurePreserving_noiseRestriction A)

theorem coeFn_liftRestrictedNoise (A : Set (ℝ × ℝ)) (X : Lp ℝ 2 (restrictedNoiseLaw A)) :
    ⇑(liftRestrictedNoise A X) =ᵐ[whiteNoiseLaw] ⇑X ∘ noiseRestriction A :=
  Lp.coeFn_compMeasurePreserving X (measurePreserving_noiseRestriction A)

/-- The closed subspace of square-integrable functions of the noise in `A`. -/
@[expose] def restrictedNoiseL2 (A : Set (ℝ × ℝ)) : Submodule ℝ (Lp ℝ 2 whiteNoiseLaw) :=
  LinearMap.range (liftRestrictedNoise A).toLinearMap

theorem isClosed_restrictedNoiseL2 (A : Set (ℝ × ℝ)) :
    IsClosed (restrictedNoiseL2 A : Set (Lp ℝ 2 whiteNoiseLaw)) :=
  (liftRestrictedNoise A).isometry.isClosedEmbedding.isClosed_range

instance (A : Set (ℝ × ℝ)) : CompleteSpace (restrictedNoiseL2 A) :=
  (isClosed_restrictedNoiseL2 A).isComplete.completeSpace_coe

/-- The simplex of ordered insertion points which all lie in `A`. -/
@[expose] def orderedSimplexWithin (n : ℕ) (A : Set (ℝ × ℝ)) : Set (Fin n → ℝ × ℝ) :=
  orderedSimplex n ∩ univ.pi fun _ ↦ A

theorem orderedSimplexWithin_subset (n : ℕ) (A : Set (ℝ × ℝ)) :
    orderedSimplexWithin n A ⊆ orderedSimplex n := inter_subset_left

theorem measurableSet_orderedSimplexWithin (n : ℕ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (orderedSimplexWithin n A) :=
  (measurableSet_orderedSimplex n).inter (MeasurableSet.univ_pi fun _ ↦ hA)

/-- The (L²) subspace of ordered tests whose insertions lie in a fixed set. -/
abbrev OrderedWienerTestsWithin (n : ℕ) (A : Set (ℝ × ℝ)) :=
  supportedL2 volume (orderedSimplexWithin n A)

instance (n : ℕ) (A : Set (ℝ × ℝ)) : CompleteSpace (OrderedWienerTestsWithin n A) :=
  (isClosed_supportedL2 volume (orderedSimplexWithin n A)).isComplete.completeSpace_coe

/-- Intersect each slab of a box with a common set. -/
@[expose] def restrictSlabs {n : ℕ} (A : Set (ℝ × ℝ)) (B : OrderedSlabBox n) (i : Fin n) :
    Set (ℝ × ℝ) :=
  B.slabs i ∩ A

private theorem iUnion_restrictSlabs (n : ℕ) (A : Set (ℝ × ℝ)) :
    (⋃ B : OrderedSlabBox n, univ.pi (restrictSlabs A B)) = orderedSimplexWithin n A := by
  ext z
  constructor
  · intro hz
    obtain ⟨B, h⟩ := mem_iUnion.mp hz
    exact ⟨B.pi_subset (fun i hi ↦ (h i hi).1), fun i hi ↦ (h i hi).2⟩
  · rintro ⟨hz, hA⟩
    obtain ⟨B, h⟩ := mem_iUnion.mp (show z ∈ ⋃ B : OrderedSlabBox n, univ.pi B.slabs by
      rwa [iUnion_orderedSlabBox])
    exact mem_iUnion.mpr ⟨B, fun i hi ↦ ⟨h i hi, hA i hi⟩⟩

private def restrictedSlabSpan (n : ℕ) (A : Set (ℝ × ℝ)) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) :=
  ⨆ B : OrderedSlabBox n, slabTensorSpan (restrictSlabs A B)

private theorem restrictedSlabSpan_topologicalClosure (n : ℕ) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) :
    (restrictedSlabSpan n A).topologicalClosure = supportedL2 volume (orderedSimplexWithin n A) := by
  have hm (B : OrderedSlabBox n) (i : Fin n) : MeasurableSet (restrictSlabs A B i) :=
    (B.measurableSet_slabs i).inter hA
  have hf (B : OrderedSlabBox n) (i : Fin n) :
      (volume : Measure (ℝ × ℝ)) (restrictSlabs A B i) ≠ ∞ :=
    ne_top_of_le_ne_top (B.volume_slabs_ne_top i) (measure_mono inter_subset_left)
  apply closure_eq_supportedL2_of_orthogonal volume
  · apply iSup_le
    intro B
    refine (slabTensorSpan (restrictSlabs A B)).le_topologicalClosure.trans ?_
    rw [slabTensorSpan_topologicalClosure (hm B) (hf B)]
    apply supportedL2_mono
    rw [← iUnion_restrictSlabs]
    exact subset_iUnion (fun C : OrderedSlabBox n ↦ univ.pi (restrictSlabs A C)) B
  · intro F hF
    rw [← iUnion_restrictSlabs]
    refine (ae_restrict_iUnion_iff _ _).mpr fun B ↦ ?_
    exact ae_eq_zero_restrict_box_of_mem_orthogonal_slabTensorSpan (hm B) (hf B)
      (Submodule.orthogonal_le (le_iSup (fun C : OrderedSlabBox n ↦ slabTensorSpan (restrictSlabs A C)) B) hF)

@[expose] def OrderedSlabProduct.of_restrictSlabs {n : ℕ} (A : Set (ℝ × ℝ)) (B : OrderedSlabBox n)
    (f : ∀ i, SupportedTests (restrictSlabs A B i)) : OrderedSlabProduct n :=
  ⟨B, fun i ↦ ⟨(f i).val, (f i).property.mono fun _ hz hn ↦ hz fun hm ↦ hn hm.1⟩⟩

/-- A product test on a restricted dyadic box is an ordered test with the
specified common support. -/
@[expose] def restrictedSlabTensor {n : ℕ} {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (B : OrderedSlabBox n) (f : ∀ i, SupportedTests (restrictSlabs A B i)) :
    OrderedWienerTestsWithin n A :=
  ⟨slabTensor f, supportedL2_mono volume
    (by rw [← iUnion_restrictSlabs]; exact subset_iUnion (fun C : OrderedSlabBox n ↦
        univ.pi (restrictSlabs A C)) B)
    (slabTensor_mem_supportedL2 (fun i ↦ (B.measurableSet_slabs i).inter hA) f)⟩

/-- Products supported in restricted dyadic boxes determine continuous maps on
the ordered simplex with that restriction. -/
theorem orderedWienerTestsWithin_continuousLinearMap_ext {n : ℕ} {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : OrderedWienerTestsWithin n A →L[ℝ] E}
    (h : ∀ B (f : ∀ i, SupportedTests (restrictSlabs A B i)),
      u (restrictedSlabTensor hA B f) = v (restrictedSlabTensor hA B f)) :
    u = v := by
  let W := OrderedWienerTestsWithin n A
  let P := W.orthogonalProjectionOnto
  let L := (u - v).comp P
  have hS : restrictedSlabSpan n A ≤ L.ker := by
    refine iSup_le fun B ↦ ?_
    rw [slabTensorSpan, Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    change u (P (slabTensor f)) - v (P (slabTensor f)) = 0
    have hP : P (slabTensor f) = restrictedSlabTensor hA B f :=
      W.orthogonalProjectionOnto_mem_subspace_eq_self (restrictedSlabTensor hA B f)
    rw [hP, h B f, sub_self]
  have hc := (restrictedSlabSpan n A).topologicalClosure_minimal hS L.isClosed_ker
  rw [restrictedSlabSpan_topologicalClosure n hA] at hc
  ext f
  have hf : u (P f.val) - v (P f.val) = 0 := hc f.property
  rw [show P f.val = f from W.orthogonalProjectionOnto_mem_subspace_eq_self f] at hf
  exact sub_eq_zero.mp hf

private theorem OrderedSlabProduct.integral_of_restrictSlabs_mem {n : ℕ} (A : Set (ℝ × ℝ))
    (B : OrderedSlabBox n) (f : ∀ i, SupportedTests (restrictSlabs A B i)) :
    (OrderedSlabProduct.of_restrictSlabs A B f).integral ∈ restrictedNoiseL2 A := by
  let F := OrderedSlabProduct.of_restrictSlabs A B f
  let g (i : Fin n) : SupportedTests A :=
    ⟨(f i).val, (f i).property.mono fun _ hz hn ↦ hz fun hm ↦ hn hm.2⟩
  let X (ω : SupportedTests A → ℝ) : ℝ := ∏ i, ω (g i)
  have hm : Measurable X := Finset.univ.measurable_fun_prod fun i _ ↦ measurable_pi_apply (g i)
  have hLp : MemLp X 2 (restrictedNoiseLaw A) :=
    (memLp_map_measure_iff hm.aestronglyMeasurable (measurable_noiseRestriction A).aemeasurable).mpr
      (memLp_elementaryWiener F.2 F.1.pairwiseDisjoint_slabs)
  refine ⟨hLp.toLp X, ?_⟩
  change liftRestrictedNoise A (hLp.toLp X) = F.integral
  apply Lp.ext
  filter_upwards [coeFn_liftRestrictedNoise A (hLp.toLp X),
    (measurePreserving_noiseRestriction A).quasiMeasurePreserving.ae_eq_comp hLp.coeFn_toLp,
    coeFn_elementaryWienerL2 F.2 F.1.pairwiseDisjoint_slabs] with ω h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

/-- If the insertions are supported inside `A`, their Wiener integral is a
function of the restricted noise in `A`. -/
theorem orderedWienerIntegral_mem_restrictedNoiseL2 {n : ℕ} {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (f : OrderedWienerTests n)
    (hf : f.val ∈ supportedL2 volume (orderedSimplexWithin n A)) :
    orderedWienerIntegral n f ∈ restrictedNoiseL2 A := by
  let I := (orderedWienerIntegral n).toContinuousLinearMap.comp
    (OrderedWienerTests n).orthogonalProjectionOnto
  let V := (restrictedNoiseL2 A).comap I.toLinearMap
  have hV : IsClosed (V : Set (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))) :=
    (isClosed_restrictedNoiseL2 A).preimage I.continuous
  have hspan : restrictedSlabSpan n A ≤ V := by
    refine iSup_le fun B ↦ ?_
    rw [slabTensorSpan, Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    let G := OrderedSlabProduct.of_restrictSlabs A B g
    have hT : slabTensor g = G.tensor := by
      apply Lp.ext
      filter_upwards [coeFn_slabTensor g, coeFn_slabTensor G.2] with z hz hG
      exact hz.trans hG.symm
    have h := OrderedSlabProduct.integral_of_restrictSlabs_mem A B g
    change I (slabTensor g) ∈ restrictedNoiseL2 A
    rw [hT]
    change orderedWienerIntegral n ((OrderedWienerTests n).orthogonalProjectionOnto G.tensor) ∈ _
    rw [show (OrderedWienerTests n).orthogonalProjectionOnto G.tensor =
        ⟨G.tensor, G.tensor_mem_orderedWienerTests⟩ from
      (OrderedWienerTests n).orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨G.tensor, G.tensor_mem_orderedWienerTests⟩, orderedWienerIntegral_tensor]
    exact h
  have hclosure := (restrictedSlabSpan n A).topologicalClosure_minimal hspan hV
  rw [restrictedSlabSpan_topologicalClosure n hA] at hclosure
  have hf' := hclosure hf
  change orderedWienerIntegral n ((OrderedWienerTests n).orthogonalProjectionOnto f.val) ∈
    restrictedNoiseL2 A at hf'
  rwa [(OrderedWienerTests n).orthogonalProjectionOnto_mem_subspace_eq_self f] at hf'

/-- The Wiener integral as an isometry into the local noise subspace. -/
@[expose] def restrictedOrderedWienerIntegral {n : ℕ} {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    OrderedWienerTestsWithin n A →ₗᵢ[ℝ] restrictedNoiseL2 A where
  toFun f :=
    let g : OrderedWienerTests n :=
      ⟨f.val, supportedL2_mono volume (orderedSimplexWithin_subset n A) f.property⟩
    ⟨orderedWienerIntegral n g, orderedWienerIntegral_mem_restrictedNoiseL2 hA g f.property⟩
  map_add' f g := Subtype.ext (map_add (orderedWienerIntegral n)
    (⟨f.val, supportedL2_mono volume (orderedSimplexWithin_subset n A) f.property⟩ : OrderedWienerTests n)
    (⟨g.val, supportedL2_mono volume (orderedSimplexWithin_subset n A) g.property⟩ : OrderedWienerTests n))
  map_smul' c f := Subtype.ext (map_smul (orderedWienerIntegral n) c
    (⟨f.val, supportedL2_mono volume (orderedSimplexWithin_subset n A) f.property⟩ : OrderedWienerTests n))
  norm_map' f := (orderedWienerIntegral n).norm_map
    ⟨f.val, supportedL2_mono volume (orderedSimplexWithin_subset n A) f.property⟩

/-- Random variables supported by disjoint noise restrictions are independent. -/
theorem indepFun_of_mem_restrictedNoiseL2 {A B : Set (ℝ × ℝ)} (hAB : Disjoint A B)
    {X Y : Lp ℝ 2 whiteNoiseLaw} (hX : X ∈ restrictedNoiseL2 A) (hY : Y ∈ restrictedNoiseL2 B) :
    IndepFun (⇑X) (⇑Y) whiteNoiseLaw := by
  obtain ⟨f, hf⟩ := hX
  obtain ⟨g, hg⟩ := hY
  let S : Bool → Set (ℝ × ℝ) := fun b ↦ if b then A else B
  have hS : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [S, hAB.symm]
  have hi := (iIndepFun_whiteNoise_of_disjoint S hS).indepFun (i := true) (j := false) (by decide)
  have hfg := hi.comp (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable
  exact hfg.congr ((coeFn_liftRestrictedNoise A f).symm.trans (ae_of_all _ fun ω ↦ congrArg (fun z : Lp ℝ 2 whiteNoiseLaw ↦ z ω) hf))
    ((coeFn_liftRestrictedNoise B g).symm.trans (ae_of_all _ fun ω ↦ congrArg (fun z : Lp ℝ 2 whiteNoiseLaw ↦ z ω) hg))

end HalfSpaceKPZ
