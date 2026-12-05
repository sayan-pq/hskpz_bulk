module

public import HalfSpaceKPZ.Probability.SHEContinuousVersions
public import HalfSpaceKPZ.Probability.SHESpatialSymmetry
import Mathlib.Tactic.Linarith

/-! # Spatial noise support of transported killed SHE kernels -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace HalfSpaceKPZ

private theorem kernelChain_spatial_mem_of_ne_zero
    {p : ℝ → ℝ → ℝ → ℝ} {S : Set ℝ}
    (hp : ∀ d x y, y ∉ S → p d x y = 0) {n : ℕ} {a b : ℝ × ℝ}
    {z : Fin n → ℝ × ℝ} (hne : kernelChain p n a b z ≠ 0) :
    ∀ i, (z i).1 ∈ S := by
  induction n generalizing a b with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n ih =>
    by_cases ht : (z 0).2 ∈ Ioo a.2 b.2
    · rw [kernelChain, ite_eq_left ht, mul_ne_zero_iff] at hne
      exact Fin.cases (by
        by_contra hy
        exact hne.1 (hp _ _ _ hy)) (ih hne.2)
    · exact False.elim (hne (by rw [kernelChain, ite_eq_right ht]))

private theorem reindex_kernelChainTest_mem_orderedWienerTestsWithin
    {e : ℝ × ℝ → ℝ × ℝ} (he : MeasurePreserving e volume volume)
    (ht : ∀ z, (e z).2 = z.2 + 0) {p : ℝ → ℝ → ℝ → ℝ}
    {a b : ℝ × ℝ} (H : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2)
    {S : Set ℝ} (hp : ∀ d x y, y ∉ S → p d x y = 0)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hsub : e ⁻¹' (S ×ˢ Ioo a.2 b.2) ⊆ A) (n : ℕ) :
    (reindexOrderedWienerTests he ht n (kernelChainTest H hab n)).val ∈
      OrderedWienerTestsWithin n A := by
  apply (mem_supportedL2_iff volume).mpr
  apply (ae_restrict_iff' (measurableSet_orderedSimplexWithin n hA).compl).mpr
  filter_upwards [
    coeFn_reindexOrderedWienerTests he ht (kernelChainTest H hab n),
    (measurePreserving_reindexOrderedPoints he n).quasiMeasurePreserving.ae_eq_comp
      (coeFn_kernelChainTest H hab n)] with z hTest hChain hz
  change _ = 0
  rw [hTest, hChain]
  change kernelChain p n a b (reindexOrderedPoints e n z) = 0
  by_contra hne
  obtain ⟨hmono, htime⟩ := kernelChain_nonzero_timeOrder hne
  obtain hspace := kernelChain_spatial_mem_of_ne_zero hp hne
  apply hz
  refine ⟨?_, fun i _ ↦ hsub ⟨hspace i, htime i⟩⟩
  change StrictMono (fun i ↦ (z i).2)
  simpa only [reindexOrderedPoints, ht, add_zero] using hmono

/-- A time-preserving pullback of an SHE kernel with spatial support in `S`
uses only noise in the pullback of the corresponding space-time rectangle. -/
theorem comp_sheChaosKernel_mem_restrictedNoiseL2_of_spatialSupport
    {e : ℝ × ℝ → ℝ × ℝ} (he : MeasurePreserving e volume volume)
    (ht : ∀ z, (e z).2 = z.2 + 0) {p : ℝ → ℝ → ℝ → ℝ}
    {a b : ℝ × ℝ} (H : GaussianKernelBound p (b.2 - a.2)) (hab : a.2 < b.2)
    {S : Set ℝ} (hp : ∀ d x y, y ∉ S → p d x y = 0)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hsub : e ⁻¹' (S ×ˢ Ioo a.2 b.2) ⊆ A) :
    Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
      (sheChaosKernel H hab) ∈ restrictedNoiseL2 A := by
  let L : Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
    Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_reindexWhiteNoise he)
  have hs := (summable_norm_sheChaosTerm H hab).of_norm
  change L.toContinuousLinearMap (sheChaosKernel H hab) ∈ _
  rw [sheChaosKernel_eq_tsum H hab, L.toContinuousLinearMap.map_tsum hs]
  refine (isClosed_restrictedNoiseL2 A).mem_of_tendsto
    (L.toContinuousLinearMap.summable hs).hasSum (.of_forall fun M ↦ ?_)
  apply (restrictedNoiseL2 A).sum_mem
  intro n _
  change L (orderedWienerIntegral n (kernelChainTest H hab n)) ∈ _
  rw [show L (orderedWienerIntegral n (kernelChainTest H hab n)) = _ from
    (orderedWienerIntegral_reindex he ht (kernelChainTest H hab n)).symm]
  exact orderedWienerIntegral_mem_restrictedNoiseL2 hA _
    (reindex_kernelChainTest_mem_orderedWienerTestsWithin he ht H hab hp hA hsub n)

private theorem indepFun_reindex_dirichlet_of_disjoint
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    {e f : ℝ × ℝ → ℝ × ℝ} (he : MeasurePreserving e volume volume)
    (hf : MeasurePreserving f volume volume)
    (het : ∀ z, (e z).2 = z.2 + 0) (hft : ∀ z, (f z).2 = z.2 + 0)
    (a b : SHEEndpointDomain (Ici 0))
    (hd : Disjoint (e ⁻¹' (Ici 0 ×ˢ Ioo a.val.1.2 a.val.2.2))
      (f ⁻¹' (Ici 0 ×ˢ Ioo b.val.1.2 b.val.2.2))) :
    IndepFun (D.kernel a ∘ reindexWhiteNoise he) (D.kernel b ∘ reindexWhiteNoise hf)
      whiteNoiseLaw := by
  have hzero : ∀ (d x y : ℝ), y ∉ Ici 0 → halfLineChainKernel dirichletHeatKernel d x y = 0 := by
    intro d x y hy
    have hy' : ¬ 0 ≤ y := hy
    simp [halfLineChainKernel, hy']
  have hl := comp_sheChaosKernel_mem_restrictedNoiseL2_of_spatialSupport he het
    (dirichletSHEKernelBound (a.val.2.2 - a.val.1.2)) a.property.2.2 hzero
    (he.measurable (measurableSet_Ici.prod measurableSet_Ioo)) Subset.rfl
  have hr := comp_sheChaosKernel_mem_restrictedNoiseL2_of_spatialSupport hf hft
    (dirichletSHEKernelBound (b.val.2.2 - b.val.1.2)) b.property.2.2 hzero
    (hf.measurable (measurableSet_Ici.prod measurableSet_Ioo)) Subset.rfl
  refine (indepFun_of_mem_restrictedNoiseL2 hd hl hr).congr ?_ ?_
  · exact (Lp.coeFn_compMeasurePreserving _ _).trans
      ((measurePreserving_reindexWhiteNoise he).quasiMeasurePreserving.ae_eq_comp (D.ae_eq a))
  · exact (Lp.coeFn_compMeasurePreserving _ _).trans
      ((measurePreserving_reindexWhiteNoise hf).quasiMeasurePreserving.ae_eq_comp (D.ae_eq b))

/-- Two killed SHE kernels on the same noise are independent when one is
pulled back to the left of a static wall and the other to the right of a
moving wall, with separated walls throughout the observation time slab. -/
theorem indepFun_dirichlet_opposedWalls
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    {z s t v : ℝ} (hz : 0 ≤ z) (hst : s < t) (hv : 0 ≤ v) (hsep : 2 * z < v * s) :
    IndepFun
      (D.kernel ⟨((z, s), (z, t)), hz, hz, hst⟩ ∘
        reindexWhiteNoise (measurePreserving_spatialAffineOnTime (by norm_num : (-1 : ℝ) ^ 2 = 1) 0 z))
      (D.kernel ⟨((z, s), (z, t)), hz, hz, hst⟩ ∘
        reindexWhiteNoise (measurePreserving_spatialAffineOnTime (by norm_num : (1 : ℝ) ^ 2 = 1) (-v) z))
      whiteNoiseLaw := by
  refine indepFun_reindex_dirichlet_of_disjoint D
    (measurePreserving_spatialAffineOnTime (by norm_num : (-1 : ℝ) ^ 2 = 1) 0 z)
    (measurePreserving_spatialAffineOnTime (by norm_num : (1 : ℝ) ^ 2 = 1) (-v) z)
    (fun _ ↦ (add_zero _).symm) (fun _ ↦ (add_zero _).symm) _ _ ?_
  rw [Set.disjoint_left]
  intro w hL hR
  change ((-1 : ℝ) * w.1 + 0 * w.2 + z, w.2) ∈ Ici 0 ×ˢ Ioo s t at hL
  change ((1 : ℝ) * w.1 + (-v) * w.2 + z, w.2) ∈ Ici 0 ×ˢ Ioo s t at hR
  have ht : s < w.2 := hL.2.1
  have hleft : 0 ≤ (-1 : ℝ) * w.1 + 0 * w.2 + z := hL.1
  have hright : 0 ≤ (1 : ℝ) * w.1 + (-v) * w.2 + z := hR.1
  linarith only [mul_le_mul_of_nonneg_left ht.le hv, hsep, hleft, hright]

end HalfSpaceKPZ
