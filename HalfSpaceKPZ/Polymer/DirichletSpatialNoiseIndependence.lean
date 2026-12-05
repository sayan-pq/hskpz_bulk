module

public import HalfSpaceKPZ.Polymer.DirichletSpatialNoiseSupport

/-! # Independence of vectors on separated Dirichlet noise carriers -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set

namespace HalfSpaceKPZ

private theorem exists_reindex_dirichlet_factorization
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    {e : ℝ × ℝ → ℝ × ℝ} (he : MeasurePreserving e volume volume)
    (ht : ∀ z, (e z).2 = z.2 + 0) (a : SHEEndpointDomain (Ici 0))
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hs : e ⁻¹' (Ici 0 ×ˢ Ioo a.val.1.2 a.val.2.2) ⊆ A) :
    ∃ f : (SupportedTests A → ℝ) → ℝ, Measurable f ∧
      D.kernel a ∘ reindexWhiteNoise he =ᵐ[whiteNoiseLaw] f ∘ noiseRestriction A := by
  have hzero : ∀ (d x y : ℝ), y ∉ Ici 0 → halfLineChainKernel dirichletHeatKernel d x y = 0 := by
    intro d x y hy
    have hy' : ¬ 0 ≤ y := hy
    simp [halfLineChainKernel,hy']
  have hm := comp_sheChaosKernel_mem_restrictedNoiseL2_of_spatialSupport he ht
    (dirichletSHEKernelBound (a.val.2.2 - a.val.1.2)) a.property.2.2 hzero hA hs
  obtain ⟨q,hq⟩ := hm
  let X := sheChaosKernel (dirichletSHEKernelBound (a.val.2.2 - a.val.1.2)) a.property.2.2
  have heq : liftRestrictedNoise A q = Lp.compMeasurePreserving (reindexWhiteNoise he)
      (measurePreserving_reindexWhiteNoise he) X := hq
  refine ⟨q,(Lp.stronglyMeasurable q).measurable,?_⟩
  have h := Lp.coeFn_compMeasurePreserving X (measurePreserving_reindexWhiteNoise he)
  rw [← heq] at h
  exact ((measurePreserving_reindexWhiteNoise he).quasiMeasurePreserving.ae_eq_comp (D.ae_eq a)).symm.trans
    (h.symm.trans (coeFn_liftRestrictedNoise A q))

/-- Any two countable vectors of killed SHE kernels are independent when
the pullback noise carriers of one vector are disjoint from the carriers
of the other. The reindexing may vary between coordinates. -/
theorem indepFun_reindex_dirichlet_blocks_of_disjoint
    {I J : Type*} [Countable I] [Countable J]
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (a : I → SHEEndpointDomain (Ici 0)) (b : J → SHEEndpointDomain (Ici 0))
    (e : I → ℝ × ℝ → ℝ × ℝ) (f : J → ℝ × ℝ → ℝ × ℝ)
    (he : ∀ i, MeasurePreserving (e i) volume volume)
    (hf : ∀ j, MeasurePreserving (f j) volume volume)
    (het : ∀ i z, (e i z).2 = z.2 + 0) (hft : ∀ j z, (f j z).2 = z.2 + 0)
    (hd : ∀ i j, Disjoint (e i ⁻¹' (Ici 0 ×ˢ Ioo (a i).val.1.2 (a i).val.2.2))
      (f j ⁻¹' (Ici 0 ×ˢ Ioo (b j).val.1.2 (b j).val.2.2))) :
    IndepFun (fun ω i ↦ D.kernel (a i) (reindexWhiteNoise (he i) ω))
      (fun ω j ↦ D.kernel (b j) (reindexWhiteNoise (hf j) ω)) whiteNoiseLaw := by
  let U (i : I) := e i ⁻¹' (Ici 0 ×ˢ Ioo (a i).val.1.2 (a i).val.2.2)
  let V (j : J) := f j ⁻¹' (Ici 0 ×ˢ Ioo (b j).val.1.2 (b j).val.2.2)
  let A := ⋃ i, U i
  let B := ⋃ j, V j
  have hA : MeasurableSet A := MeasurableSet.iUnion
    fun i ↦ (he i).measurable (measurableSet_Ici.prod measurableSet_Ioo)
  have hB : MeasurableSet B := MeasurableSet.iUnion
    fun j ↦ (hf j).measurable (measurableSet_Ici.prod measurableSet_Ioo)
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro w hw₁ hw₂
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw₁
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw₂
    exact Set.disjoint_left.mp (hd i j) hi hj
  choose L mL hL using fun i ↦
    exists_reindex_dirichlet_factorization D (he i) (het i) (a i) hA (subset_iUnion U i)
  choose R mR hR using fun j ↦
    exists_reindex_dirichlet_factorization D (hf j) (hft j) (b j) hB (subset_iUnion V j)
  let S : Bool → Set (ℝ × ℝ) := fun b ↦ if b then A else B
  have hS : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [S,hAB.symm]
  have hI := (iIndepFun_whiteNoise_of_disjoint S hS).indepFun (i := true) (j := false) (by decide)
  change IndepFun (noiseRestriction A) (noiseRestriction B) whiteNoiseLaw at hI
  have h := hI.comp (Measurable.of_eval mL) (Measurable.of_eval mR)
  refine h.congr ?_ ?_
  · filter_upwards [ae_all_iff.mpr hL] with ω hw
    funext i
    exact (hw i).symm
  · filter_upwards [ae_all_iff.mpr hR] with ω hw
    funext j
    exact (hw j).symm

end HalfSpaceKPZ
