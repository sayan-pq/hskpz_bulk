module

public import HalfSpaceKPZ.Probability.SlabWiener
import Mathlib.Order.WellFounded

/-! # Inner products of elementary integrals from a common partition -/

public section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace HalfSpaceKPZ

variable {I J K : Type*} [Fintype I] [Fintype K] {S : J → Set (ℝ × ℝ)}

private noncomputable def fillSlabTests (k : I → J) (f : ∀ i, SupportedTests (S (k i)))
    (j : J) : SupportedTests (S j) := by
  classical
  by_cases h : ∃ i, k i = j
  · exact ⟨(f h.choose).val, (f h.choose).property.mono fun _ hz hj ↦
      hz (fun hh ↦ hj (h.choose_spec ▸ hh))⟩
  · have hz : ⇑(0 : NoiseTests) =ᵐ[volume] (0 : (ℝ × ℝ) → ℝ) := Lp.coeFn_zero ℝ 2 volume
    exact ⟨0, hz.mono fun _ hz _ ↦ hz⟩

private theorem fillSlabTests_apply_image {k : I → J} (hk : Function.Injective k)
    (f : ∀ i, SupportedTests (S (k i))) (i : I) :
    fillSlabTests k f (k i) = f i := by
  classical
  have h : ∃ i', k i' = k i := ⟨i, rfl⟩
  have hi : h.choose = i := hk h.choose_spec
  apply Subtype.ext
  rw [fillSlabTests, dite_eq_left h]
  exact congrArg (fun j ↦ (f j).val) hi

private theorem elementaryWiener_eq_prod_image [DecidableEq J] {k : I → J}
    (hk : Function.Injective k) (f : ∀ i, SupportedTests (S (k i))) (ω : NoiseTests → ℝ) :
    elementaryWiener f ω = ∏ j ∈ Finset.univ.image k, ω (fillSlabTests k f j).val := by
  rw [Finset.prod_image hk.injOn]
  unfold elementaryWiener
  exact Finset.prod_congr rfl fun i _ ↦ by rw [fillSlabTests_apply_image hk]

/-- Elementary integrals using two different subsets of a disjoint family have zero
inner product. The number of slabs may differ between the two integrals. -/
theorem inner_elementaryWienerL2_eq_zero_of_range_ne {k : I → J} {l : K → J}
    (hk : Function.Injective k) (hl : Function.Injective l) (hne : range k ≠ range l)
    (f : ∀ i, SupportedTests (S (k i))) (g : ∀ i, SupportedTests (S (l i)))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    ⟪elementaryWienerL2 f (hS.comp_of_injective hk),
      elementaryWienerL2 g (hS.comp_of_injective hl)⟫_ℝ = 0 := by
  classical
  have hne' : Finset.univ.image k ≠ Finset.univ.image l := by
    intro h
    exact hne (by simpa [Finset.coe_image] using congrArg (fun s : Finset J ↦ (s : Set J)) h)
  rw [L2.inner_def, ← integral_mul_finset_whiteNoise_eq_zero _ _ hne'
    (fillSlabTests k f) (fillSlabTests l g) hS]
  apply integral_congr_ae
  filter_upwards [coeFn_elementaryWienerL2 f (hS.comp_of_injective hk),
    coeFn_elementaryWienerL2 g (hS.comp_of_injective hl)] with ω hf hg
  change ⟪elementaryWienerL2 f (hS.comp_of_injective hk) ω,
    elementaryWienerL2 g (hS.comp_of_injective hl) ω⟫_ℝ = _
  rw [hf, hg, Real.inner_apply, elementaryWiener_eq_prod_image hk,
    elementaryWiener_eq_prod_image hl, mul_comm]

/-- The spatial product and Wiener product have matching inner products for two
increasing selections of the same family of disjoint time slabs. -/
theorem gridWiener_gram [LinearOrder I] [LinearOrder J] [WellFoundedLT I]
    {k l : I → J} (hk : StrictMono k) (hl : StrictMono l)
    (f : ∀ i, SupportedTests (S (k i))) (g : ∀ i, SupportedTests (S (l i)))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    ⟪slabTensor f, slabTensor g⟫_ℝ =
      ⟪elementaryWienerL2 f (hS.comp_of_injective hk.injective),
        elementaryWienerL2 g (hS.comp_of_injective hl.injective)⟫_ℝ := by
  classical
  by_cases he : k = l
  · subst l
    rw [inner_slabTensor, inner_elementaryWienerL2]
  · rw [inner_elementaryWienerL2_eq_zero_of_range_ne hk.injective hl.injective
      (fun hr ↦ he ((hk.range_inj_of_wellFoundedLT hl).1 hr)) f g hS,
      inner_slabTensor]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (inner_eq_zero_of_disjoint_support (hS hi) (f i) (g i))

end HalfSpaceKPZ
