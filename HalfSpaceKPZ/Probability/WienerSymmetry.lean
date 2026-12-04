module

public import HalfSpaceKPZ.Probability.OrderedIntervalTests
public import HalfSpaceKPZ.Probability.NoiseSymmetry
import Mathlib.Tactic.Linarith

/-! # Transport of the ordered Wiener integral under spatial transformations -/

noncomputable section

public section

open MeasureTheory Set
open scoped BigOperators

namespace HalfSpaceKPZ

/-- The simultaneous change of white-noise coordinates induced by a
measure-preserving change of the underlying space-time coordinates. -/
@[expose] def reindexWhiteNoise {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) (ω : NoiseTests → ℝ) (f : NoiseTests) : ℝ :=
  ω (Lp.compMeasurePreserving e he f)

theorem measurePreserving_reindexWhiteNoise {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) :
    MeasurePreserving (reindexWhiteNoise he) whiteNoiseLaw whiteNoiseLaw :=
  ⟨Measurable.of_eval fun f ↦ measurable_pi_apply (Lp.compMeasurePreserving e he f),
    map_whiteNoiseLaw_compMeasurePreserving he⟩

/-- Transform each coordinate of an ordered test by the same map. -/
@[expose] def reindexOrderedPoints (e : ℝ × ℝ → ℝ × ℝ) (n : ℕ)
    (z : Fin n → ℝ × ℝ) (i : Fin n) : ℝ × ℝ :=
  e (z i)

theorem measurePreserving_reindexOrderedPoints {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) (n : ℕ) :
    MeasurePreserving (reindexOrderedPoints e n) volume volume :=
  volume_preserving_pi fun _ ↦ he

private theorem compMeasurePreserving_mem_orderedWienerTests {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) {δ : ℝ} (ht : ∀ z, (e z).2 = z.2 + δ)
    {n : ℕ} (f : OrderedWienerTests n) :
    Lp.compMeasurePreserving (reindexOrderedPoints e n) (measurePreserving_reindexOrderedPoints he n) f.val
      ∈ OrderedWienerTests n := by
  let he' := measurePreserving_reindexOrderedPoints he n
  have hf : ∀ᵐ z ∂(volume : Measure (Fin n → ℝ × ℝ)).restrict (orderedSimplex n)ᶜ,
      f.val z = 0 := (mem_supportedL2_iff volume).mp f.property
  have hF := (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mp hf
  apply (mem_supportedL2_iff volume).mpr
  apply (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mpr
  filter_upwards [Lp.coeFn_compMeasurePreserving f.val he', he'.quasiMeasurePreserving.ae hF]
    with z hz hfz hnot
  rw [hz]
  apply hfz
  change ¬ StrictMono (fun i ↦ (e (z i)).2)
  change ¬ StrictMono (fun i ↦ (z i).2) at hnot
  simpa only [ht, StrictMono, add_lt_add_iff_right] using hnot

/-- Pullback of ordered tests by a Lebesgue-preserving map which translates time. -/
def reindexOrderedWienerTests {e : ℝ × ℝ → ℝ × ℝ} (he : MeasurePreserving e volume volume)
    {δ : ℝ} (ht : ∀ z, (e z).2 = z.2 + δ)
    (n : ℕ) : OrderedWienerTests n →ₗᵢ[ℝ] OrderedWienerTests n where
  toFun f := ⟨_, compMeasurePreserving_mem_orderedWienerTests he ht f⟩
  map_add' f g := Subtype.ext (map_add (Lp.compMeasurePreservingₗᵢ ℝ _
    (measurePreserving_reindexOrderedPoints he n)) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (Lp.compMeasurePreservingₗᵢ ℝ _
    (measurePreserving_reindexOrderedPoints he n)) c f.val)
  norm_map' f := Lp.norm_compMeasurePreserving f.val (measurePreserving_reindexOrderedPoints he n)

theorem coeFn_reindexOrderedWienerTests {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) {δ : ℝ} (ht : ∀ z, (e z).2 = z.2 + δ) {n : ℕ}
    (f : OrderedWienerTests n) :
    ⇑(reindexOrderedWienerTests he ht n f).val =ᵐ[volume] ⇑f.val ∘ reindexOrderedPoints e n :=
  Lp.coeFn_compMeasurePreserving f.val (measurePreserving_reindexOrderedPoints he n)

private def reindexSlabTest {e : ℝ × ℝ → ℝ × ℝ} (he : MeasurePreserving e volume volume)
    {A B : Set (ℝ × ℝ)} (h : e ⁻¹' A ⊆ B) (f : SupportedTests A) : SupportedTests B := by
  refine ⟨Lp.compMeasurePreserving e he f.val, ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving f.val he, he.quasiMeasurePreserving.ae f.property]
    with z hz hf hzB
  exact hz.trans (hf (fun hA ↦ hzB (h hA)))

/-- Reindex the space-time coordinates and permute the noise insertion labels. -/
@[expose] def permuteOrderedPoints {n : ℕ} (e : ℝ × ℝ → ℝ × ℝ) (σ : Equiv.Perm (Fin n))
    (z : Fin n → ℝ × ℝ) (i : Fin n) : ℝ × ℝ :=
  e (z (σ i))

theorem measurePreserving_permuteOrderedPoints {n : ℕ} {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permuteOrderedPoints e σ) volume volume := by
  let β : Fin n → Type := fun _ ↦ ℝ × ℝ
  have h := volume_measurePreserving_piCongrLeft β σ.symm
  convert (measurePreserving_reindexOrderedPoints he n).comp h using 1
  funext z i
  have hi := MeasurableEquiv.piCongrLeft_apply_apply (β := β) σ.symm z (σ i)
  rw [Equiv.symm_apply_apply] at hi
  exact congrArg e hi.symm

private theorem compMeasurePreserving_mem_orderedWienerTests_perm {n : ℕ}
    {e : ℝ × ℝ → ℝ × ℝ} (he : MeasurePreserving e volume volume) (σ : Equiv.Perm (Fin n))
    (hs : permuteOrderedPoints e σ ⁻¹' orderedSimplex n ⊆ orderedSimplex n)
    (f : OrderedWienerTests n) :
    Lp.compMeasurePreserving _ (measurePreserving_permuteOrderedPoints he σ) f.val ∈
      OrderedWienerTests n := by
  let he' := measurePreserving_permuteOrderedPoints he σ
  have hf := (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mp
    ((mem_supportedL2_iff volume).mp f.property)
  apply (mem_supportedL2_iff volume).mpr
  apply (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mpr
  filter_upwards [Lp.coeFn_compMeasurePreserving f.val he', he'.quasiMeasurePreserving.ae hf]
    with z hz hfz hnot
  exact hz.trans (hfz fun h ↦ hnot (hs h))

/-- Pull back an ordered test under a measure-preserving transformation
that preserves the ordered simplex after permutation. -/
def permuteOrderedWienerTests {n : ℕ} {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) (σ : Equiv.Perm (Fin n))
    (hs : permuteOrderedPoints e σ ⁻¹' orderedSimplex n ⊆ orderedSimplex n) :
    OrderedWienerTests n →ₗᵢ[ℝ] OrderedWienerTests n where
  toFun f := ⟨_, compMeasurePreserving_mem_orderedWienerTests_perm he σ hs f⟩
  map_add' f g := Subtype.ext (map_add (Lp.compMeasurePreservingₗᵢ ℝ _
    (measurePreserving_permuteOrderedPoints he σ)) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (Lp.compMeasurePreservingₗᵢ ℝ _
    (measurePreserving_permuteOrderedPoints he σ)) c f.val)
  norm_map' f := Lp.norm_compMeasurePreserving f.val (measurePreserving_permuteOrderedPoints he σ)

theorem coeFn_permuteOrderedWienerTests {n : ℕ} {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) (σ : Equiv.Perm (Fin n))
    (hs : permuteOrderedPoints e σ ⁻¹' orderedSimplex n ⊆ orderedSimplex n)
    (f : OrderedWienerTests n) :
    ⇑(permuteOrderedWienerTests he σ hs f).val =ᵐ[volume] ⇑f.val ∘ permuteOrderedPoints e σ :=
  Lp.coeFn_compMeasurePreserving f.val (measurePreserving_permuteOrderedPoints he σ)

/-- An ordered change of space-time variables commutes with Wiener integration
when it carries ordered slab products to ordered slab products. -/
theorem orderedWienerIntegral_permute {n : ℕ} {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) (σ : Equiv.Perm (Fin n))
    (hs : permuteOrderedPoints e σ ⁻¹' orderedSimplex n ⊆ orderedSimplex n)
    (transport : OrderedIntervalTests n → OrderedIntervalTests n)
    (hTest : ∀ F i, ((transport F).test (σ i)).val = Lp.compMeasurePreserving e he (F.test i).val)
    (f : OrderedWienerTests n) :
    orderedWienerIntegral n (permuteOrderedWienerTests he σ hs f) =
      Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
        (orderedWienerIntegral n f) := by
  let A := permuteOrderedWienerTests he σ hs
  let B : Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
    Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_reindexWhiteNoise he)
  let I := orderedWienerIntegral n
  let L := I.toContinuousLinearMap.comp A.toContinuousLinearMap
  let R := B.toContinuousLinearMap.comp I.toContinuousLinearMap
  have hLR : L = R := by
    apply orderedWienerTests_continuousLinearMap_ext
    intro F
    let F' := F.toIntervalTests
    let G := transport F'
    have hTF : ⇑F.tensor =ᵐ[volume] fun z ↦ ∏ i, (F'.test i).val (z i) := by
      rw [← F.toIntervalTests_tensor]
      exact coeFn_slabTensor F'.test
    have hIF : ⇑F.integral =ᵐ[whiteNoiseLaw] elementaryWiener F'.test := by
      rw [← F.toIntervalTests_integral]
      exact coeFn_elementaryWienerL2 F'.test F'.pairwiseDisjoint_slab
    have hG : A ⟨F.tensor, F.tensor_mem_orderedWienerTests⟩ =
        ⟨G.tensor, G.tensor_mem_orderedWienerTests⟩ := by
      apply Subtype.ext
      apply Lp.ext
      have hp := (measurePreserving_permuteOrderedPoints he σ).quasiMeasurePreserving
      have hc (i : Fin n) : ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
          (G.test (σ i)).val (z (σ i)) = (F'.test i).val (e (z (σ i))) := by
        have hq := Measure.quasiMeasurePreserving_eval
          (fun _ : Fin n ↦ (volume : Measure (ℝ × ℝ))) (σ i)
        rw [hTest F' i]
        exact hq.ae_eq_comp (Lp.coeFn_compMeasurePreserving (F'.test i).val he)
      filter_upwards [coeFn_permuteOrderedWienerTests he σ hs ⟨F.tensor, F.tensor_mem_orderedWienerTests⟩,
        hp.ae_eq_comp hTF, coeFn_slabTensor G.test, ae_all_iff.mpr hc]
        with z hz hF hG hc
      rw [show (A ⟨F.tensor, F.tensor_mem_orderedWienerTests⟩).val z = _ from hz]
      change F.tensor (permuteOrderedPoints e σ z) = G.tensor z
      rw [show F.tensor (permuteOrderedPoints e σ z) = _ from hF, show G.tensor z = _ from hG]
      exact Fintype.prod_equiv σ _ _ fun i ↦ (hc i).symm
    change I (A _) = B (I _)
    rw [hG, orderedWienerIntegral_intervalTensor, orderedWienerIntegral_tensor]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving F.integral (measurePreserving_reindexWhiteNoise he),
      (measurePreserving_reindexWhiteNoise he).quasiMeasurePreserving.ae_eq_comp hIF,
      coeFn_elementaryWienerL2 G.test G.pairwiseDisjoint_slab] with ω hω hF hG
    rw [show G.integral ω = _ from hG, show B F.integral ω = _ from hω]
    change elementaryWiener G.test ω = F.integral (reindexWhiteNoise he ω)
    rw [show F.integral (reindexWhiteNoise he ω) = _ from hF]
    exact (Fintype.prod_equiv σ _ _ fun i ↦ congrArg ω (hTest F' i).symm).symm
  exact DFunLike.congr_fun hLR f

/-- An ordered noise integral commutes with a measure-preserving change of
coordinates which translates time. -/
theorem orderedWienerIntegral_reindex {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) {δ : ℝ} (ht : ∀ z, (e z).2 = z.2 + δ) {n : ℕ}
    (f : OrderedWienerTests n) :
    orderedWienerIntegral n (reindexOrderedWienerTests he ht n f) =
      Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
        (orderedWienerIntegral n f) := by
  have hs : permuteOrderedPoints e (Equiv.refl (Fin n)) ⁻¹' orderedSimplex n ⊆ orderedSimplex n := by
    intro z hz
    change StrictMono (fun i ↦ (e (z i)).2) at hz
    change StrictMono (fun i ↦ (z i).2)
    simpa only [ht, StrictMono, add_lt_add_iff_right] using hz
  let G (F : OrderedIntervalTests n) : OrderedIntervalTests n := {
    lower := fun i ↦ F.lower i - δ
    upper := fun i ↦ F.upper i - δ
    ordered := by
      intro i j hij
      exact sub_le_sub_right (F.ordered hij) δ
    test := fun i ↦ reindexSlabTest he (by
      intro z hz
      change F.lower i < (e z).2 ∧ (e z).2 < F.upper i at hz
      change F.lower i - δ < z.2 ∧ z.2 < F.upper i - δ
      rw [ht] at hz
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩) (F.test i) }
  have h := orderedWienerIntegral_permute he (Equiv.refl (Fin n)) hs G (fun _ _ ↦ rfl) f
  have hTest : permuteOrderedWienerTests he (Equiv.refl (Fin n)) hs f =
      reindexOrderedWienerTests he ht n f := by
    apply Subtype.ext
    rfl
  rwa [hTest] at h

/-- Negate the time coordinate, leaving space fixed. -/
@[expose] def reflectTime (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

theorem measurePreserving_reflectTime : MeasurePreserving reflectTime volume volume :=
  measurePreserving_timeReflect

/-- Reversing the insertion labels and the times preserves strict time order. -/
theorem reverseOrderedPoints_supported (n : ℕ) :
    permuteOrderedPoints reflectTime (Fin.revPerm (n := n)) ⁻¹' orderedSimplex n ⊆ orderedSimplex n := by
  intro z hz i j hij
  change StrictMono (fun i : Fin n ↦ -(z i.rev).2) at hz
  have h := hz (Fin.rev_lt_rev.mpr hij)
  simpa only [Fin.rev_rev, neg_lt_neg_iff] using h

private def reverseIntervalTests {n : ℕ} (F : OrderedIntervalTests n) : OrderedIntervalTests n where
  lower i := -F.upper i.rev
  upper i := -F.lower i.rev
  ordered i j hij := neg_le_neg (F.ordered (Fin.rev_lt_rev.mpr hij))
  test i := reindexSlabTest measurePreserving_reflectTime (by
    intro z hz
    change F.lower i.rev < -z.2 ∧ -z.2 < F.upper i.rev at hz
    change -F.upper i.rev < z.2 ∧ z.2 < -F.lower i.rev
    exact ⟨neg_lt.mp hz.2, lt_neg.mp hz.1⟩) (F.test i.rev)

/-- Reversal of the time axis and the ordered insertion labels transports
multiple Wiener integration by time-reflecting the white noise. -/
theorem orderedWienerIntegral_reflectTime {n : ℕ} (f : OrderedWienerTests n) :
    orderedWienerIntegral n (permuteOrderedWienerTests measurePreserving_reflectTime Fin.revPerm
      (reverseOrderedPoints_supported n) f) =
    Lp.compMeasurePreserving (reindexWhiteNoise measurePreserving_reflectTime)
      (measurePreserving_reindexWhiteNoise measurePreserving_reflectTime) (orderedWienerIntegral n f) := by
  apply orderedWienerIntegral_permute _ _ _ reverseIntervalTests _ f
  intro F i
  change Lp.compMeasurePreserving reflectTime measurePreserving_reflectTime (F.test i.rev.rev).val =
    Lp.compMeasurePreserving reflectTime measurePreserving_reflectTime (F.test i).val
  rw [Fin.rev_rev]

end HalfSpaceKPZ
