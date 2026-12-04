module

public import HalfSpaceKPZ.Probability.OrderedSlabs
public import HalfSpaceKPZ.Probability.GridWiener
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Refinement of elementary Wiener integrals along time grids -/

public section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace HalfSpaceKPZ

section Split

variable {J : Type*} {S : J → Set (ℝ × ℝ)}

/-- Cut an (L²) test by the indicator of a measurable slab. -/
noncomputable def cutSlabTest (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (f : NoiseTests) : SupportedTests A :=
  ⟨((Lp.memLp f).indicator hA.nullMeasurableSet).toLp (A.indicator f),
    (((Lp.memLp f).indicator hA.nullMeasurableSet).coeFn_toLp).mono fun _ hz h ↦
      hz.trans (indicator_of_notMem h _)⟩

theorem coeFn_cutSlabTest (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (f : NoiseTests) :
    ⇑(cutSlabTest A hA f).val =ᵐ[volume] A.indicator (⇑f) :=
  ((Lp.memLp f).indicator hA.nullMeasurableSet).coeFn_toLp

/-- A test supported in a finite union of disjoint cells is the sum of its restrictions. -/
theorem sum_cutSlabTest {A : Set (ℝ × ℝ)} (f : SupportedTests A) (D : Finset J)
    (hm : ∀ j, MeasurableSet (S j))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hA : A ⊆ ⋃ j ∈ D, S j) :
    (∑ j : D, (cutSlabTest (S j) (hm j) f.val).val) = f.val := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : D ↦ (cutSlabTest (S j) (hm j) f.val).val),
    ae_all_iff.mpr (fun j : D ↦ coeFn_cutSlabTest (S j) (hm j) f.val),
    f.property] with z hsum hcut hf
  rw [hsum]
  simp_rw [hcut]
  by_cases hz : z ∈ ⋃ j ∈ D, S j
  · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz
    let jD : D := ⟨j, hj⟩
    rw [Finset.sum_eq_single_of_mem jD (Finset.mem_univ _) (fun k _ hk ↦ ?_)]
    · exact indicator_of_mem hzj _
    · exact indicator_of_notMem (fun h ↦
        disjoint_left.mp (hS (fun he ↦ hk (Subtype.ext he))) h hzj) _
  · rw [hf (notMem_subset hA hz)]
    exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
      (fun hzj ↦ hz (mem_iUnion₂.mpr ⟨j.val, j.property, hzj⟩)) _

end Split

section Products

variable {I J : Type*} [Fintype I] [DecidableEq I]
  {A : I → Set (ℝ × ℝ)} {S : J → Set (ℝ × ℝ)}
  (D : I → Finset J) (f : ∀ i, SupportedTests (A i))
  (g : ∀ i, (j : D i) → SupportedTests (S j))
  (hf : ∀ i, (∑ j : D i, (g i j).val) = (f i).val)

include hf in
/-- A product test splits into products over the selections of one cell per factor. -/
theorem slabTensor_sum_refinement :
    slabTensor f = ∑ a : ∀ i, D i, slabTensor (fun i ↦ g i (a i)) := by
  classical
  have hsum (i : I) : ∀ᵐ z : I → ℝ × ℝ ∂volume,
      (f i).val (z i) = ∑ j : D i, (g i j).val (z i) := by
    have h := Lp.coeFn_fun_finsetSum Finset.univ fun j : D i ↦ (g i j).val
    rw [hf i] at h
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : I ↦ (volume : Measure (ℝ × ℝ))) i).ae_eq_comp h
  apply Lp.ext
  filter_upwards [coeFn_slabTensor f, ae_all_iff.mpr hsum,
    Lp.coeFn_fun_finsetSum Finset.univ (fun a : ∀ i, D i ↦ slabTensor (fun i ↦ g i (a i))),
    ae_all_iff.mpr (fun a : ∀ i, D i ↦ coeFn_slabTensor (fun i ↦ g i (a i)))] with z hF hsum hG hprod
  rw [hF, hG]
  simp_rw [hsum, hprod]
  exact Fintype.prod_sum (fun i j ↦ (g i j).val (z i))

include hf in
/-- Splitting each noise test over a finer partition gives the matching expansion
of the stochastic products in (L²). -/
theorem elementaryWienerL2_sum_refinement
    (hA : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hS : ∀ a : ∀ i, D i, Pairwise (fun i j ↦ Disjoint (S (a i)) (S (a j)))) :
    elementaryWienerL2 f hA =
      ∑ a : ∀ i, D i, elementaryWienerL2 (fun i ↦ g i (a i)) (hS a) := by
  classical
  have hsum (i : I) : ∀ᵐ ω ∂whiteNoiseLaw, ω (f i).val = ∑ j : D i, ω (g i j).val := by
    have hlin : (∑ j : D i, whiteNoiseIntegral (g i j).val) = whiteNoiseIntegral (f i).val := by
      rw [← map_sum, hf i]
    filter_upwards [coeFn_whiteNoiseIntegral (f i).val,
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : D i ↦ whiteNoiseIntegral (g i j).val),
      ae_all_iff.mpr (fun j : D i ↦ coeFn_whiteNoiseIntegral (g i j).val)] with ω hF hG hg
    rw [← hF, ← hlin, hG]
    exact Finset.sum_congr rfl fun j _ ↦ hg j
  apply Lp.ext
  filter_upwards [coeFn_elementaryWienerL2 f hA, ae_all_iff.mpr hsum,
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun a : ∀ i, D i ↦ elementaryWienerL2 (fun i ↦ g i (a i)) (hS a)),
    ae_all_iff.mpr (fun a : ∀ i, D i ↦ coeFn_elementaryWienerL2 (fun i ↦ g i (a i)) (hS a))]
    with ω hF hsum hG hprod
  rw [hF, hG]
  simp_rw [hprod, elementaryWiener, hsum]
  exact Fintype.prod_sum (fun i j ↦ ω (g i j).val)

end Products

/-- The indices of the cells into which a dyadic time interval is subdivided. -/
def dyadicChildren (m l : ℕ) (k : ℤ) : Finset ℤ :=
  Finset.Ico (k * 2 ^ (l - m)) ((k + 1) * 2 ^ (l - m))

theorem dyadicSlab_subset_iUnion_children {m l M N : ℕ} (hml : m ≤ l) (hMN : M ≤ N)
    (k : ℤ) : dyadicSlab m M k ⊆ ⋃ j ∈ dyadicChildren m l k, dyadicSlab l N j := by
  intro z hz
  have htime : (k : ℝ) / 2 ^ m ≤ z.2 ∧ z.2 < ((k : ℝ) + 1) / 2 ^ m := hz.2
  let j : ℤ := ⌊(2 : ℝ) ^ l * z.2⌋
  have hpow : (2 : ℝ) ^ l = 2 ^ m * 2 ^ (l - m) := by
    rw [← pow_add, Nat.add_sub_of_le hml]
  have hleft := (div_le_iff₀ (by positivity)).mp htime.1
  have hright := (lt_div_iff₀ (by positivity)).mp htime.2
  have hjleft : k * 2 ^ (l - m) ≤ j := by
    apply Int.le_floor.mpr
    push_cast
    rw [hpow]
    convert mul_le_mul_of_nonneg_right hleft (show 0 ≤ (2 : ℝ) ^ (l - m) by positivity) using 1
    ring
  have hjright : j < (k + 1) * 2 ^ (l - m) := by
    apply Int.floor_lt.mpr
    push_cast
    rw [hpow]
    convert mul_lt_mul_of_pos_right hright (show 0 < (2 : ℝ) ^ (l - m) by positivity) using 1
    ring
  refine mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨hjleft, hjright⟩, ?_⟩
  have hsp : z.1 ∈ Icc (-(M : ℝ)) (M : ℝ) := hz.1
  have hMN' : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
  refine ⟨Icc_subset_Icc (neg_le_neg hMN') hMN' hsp, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Int.floor_le _)
  · exact (lt_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Int.lt_floor_add_one _)

theorem lt_of_mem_dyadicChildren {m l : ℕ} {a b i j : ℤ} (hab : a < b)
    (hi : i ∈ dyadicChildren m l a) (hj : j ∈ dyadicChildren m l b) : i < j := by
  have hij := (Finset.mem_Ico.mp hi).2
  have hji := (Finset.mem_Ico.mp hj).1
  exact hij.trans_le ((mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hab)
    (by positivity)).trans hji)

end HalfSpaceKPZ
