import SixVertexJams.AiryFredholmBounds
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Finite-time point counts and factorial moments
-/

namespace SixVertexJams.Airy

open MeasureTheory Set LineEnsemble
open scoped ENNReal

noncomputable section

/-- The labels of ensemble points belonging to a given region. -/
def regionLabels (T : Finset ℝ) (A : Set (T × ℝ)) (L : Ensemble) : Set (T × ℕ) :=
  {z | (z.1, L z.2 z.1.val) ∈ A}

/-- The number of labeled points, allowing infinitely many labels. -/
def regionCount (T : Finset ℝ) (A : Set (T × ℝ)) (L : Ensemble) : ℝ≥0∞ :=
  Measure.count (regionLabels T A L)

/-- The test for all entries of a tuple lying in the region. -/
def regionTupleTest (T : Finset ℝ) (A : Set (T × ℝ)) (n : ℕ) :
    (Fin n → T × ℝ) → ℝ≥0∞ :=
  (Set.univ.pi (fun _ : Fin n => A)).indicator fun _ => 1

theorem measurable_regionTupleTest (T : Finset ℝ) (A : Set (T × ℝ))
    (hA : MeasurableSet A) (n : ℕ) : Measurable (regionTupleTest T A n) :=
  measurable_const.indicator (MeasurableSet.univ_pi fun _ => hA)

theorem measurable_sumDistinctPoints (T : Finset ℝ) (n : ℕ)
    {f : (Fin n → T × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun L : Ensemble => sumDistinctPoints T n L f) := by
  classical
  unfold sumDistinctPoints
  apply Measurable.tsum
  intro z
  split_ifs
  · exact hf.comp (Measurable.of_eval fun i =>
      measurable_const.prodMk (LineEnsemble.measurable_eval (z i).2 (z i).1.val))
  · exact measurable_const

private def regionTuples (T : Finset ℝ) (A : Set (T × ℝ)) (L : Ensemble) (n : ℕ) :
    Set (Fin n → T × ℕ) :=
  {z | Function.Injective z ∧ ∀ i, z i ∈ regionLabels T A L}

private theorem sumDistinctPoints_regionTupleTest_eq_count (T : Finset ℝ) (A : Set (T × ℝ))
    (L : Ensemble) (n : ℕ) :
    sumDistinctPoints T n L (regionTupleTest T A n) = Measure.count (regionTuples T A L n) := by
  classical
  have hMeas : MeasurableSet (regionTuples T A L n) :=
    (regionTuples T A L n).to_countable.measurableSet
  rw [← setLIntegral_one, ← lintegral_indicator hMeas, lintegral_count]
  unfold sumDistinctPoints regionTupleTest
  apply tsum_congr
  intro z
  by_cases hz : Function.Injective z
  · rw [if_pos hz]
    have he : z ∈ regionTuples T A L n ↔
        (fun i => ((z i).1, L (z i).2 (z i).1.val)) ∈ Set.univ.pi (fun _ : Fin n => A) := by
      simp only [regionTuples, Set.mem_setOf_eq, hz, true_and, Set.mem_univ_pi]
      rfl
    by_cases h : z ∈ regionTuples T A L n
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (he.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (he.not.mp h)]
  · rw [if_neg hz, Set.indicator_of_notMem (fun (h : z ∈ regionTuples T A L n) => hz h.1)]

theorem sumDistinctPoints_region_one (T : Finset ℝ) (A : Set (T × ℝ)) (L : Ensemble) :
    sumDistinctPoints T 1 L (regionTupleTest T A 1) = regionCount T A L := by
  classical
  unfold sumDistinctPoints regionTupleTest regionCount
  have hMeas : MeasurableSet (regionLabels T A L) :=
    (regionLabels T A L).to_countable.measurableSet
  rw [← setLIntegral_one, ← lintegral_indicator hMeas, lintegral_count]
  let e : (Fin 1 → T × ℕ) ≃ T × ℕ := Equiv.funUnique (Fin 1) (T × ℕ)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  rw [if_pos (Function.injective_of_subsingleton z)]
  have he : e z ∈ regionLabels T A L ↔
      (fun i => ((z i).1, L (z i).2 (z i).1.val)) ∈ Set.univ.pi (fun _ : Fin 1 => A) := by
    rw [Set.mem_univ_pi]
    constructor
    · intro h i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact h
    · exact fun h => h 0
  by_cases h : e z ∈ regionLabels T A L
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (he.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (he.not.mp h)]

theorem measurable_regionCount (T : Finset ℝ) (A : Set (T × ℝ)) (hA : MeasurableSet A) :
    Measurable (regionCount T A) := by
  rw [← show (fun L => sumDistinctPoints T 1 L (regionTupleTest T A 1)) = regionCount T A from
    funext (sumDistinctPoints_region_one T A)]
  exact measurable_sumDistinctPoints T 1 (measurable_regionTupleTest T A hA 1)

theorem regionLabels_finite_ae {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (T : Finset ℝ) (A : Set (T × ℝ)) (hA : MeasurableSet A) (x₀ : ℝ)
    (hx₀ : ∀ z ∈ A, x₀ ≤ z.2) :
    ∀ᵐ L ∂μ, (regionLabels T A L).Finite := by
  obtain ⟨C, hC, hBd⟩ := exists_correlationDensity_lintegral_bound T A hA x₀ hx₀
  have hI : (∫⁻ L, regionCount T A L ∂μ) < ∞ := by
    simp_rw [← sumDistinctPoints_region_one T A]
    rw [(hμ.2.2 T 1).2 _ (measurable_regionTupleTest T A hA 1)]
    refine (lintegral_mono fun z => ?_).trans_lt ((hBd 1).trans_lt ENNReal.ofReal_lt_top)
    by_cases hz : z ∈ Set.univ.pi (fun _ : Fin 1 => A)
    · simp only [regionTupleTest, Set.indicator_of_mem hz, one_mul]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    · simp [regionTupleTest, Set.indicator_of_notMem hz]
  filter_upwards [ae_lt_top (measurable_regionCount T A hA) hI.ne] with L hL
  by_contra! hInfinite
  exact hL.ne (Measure.count_apply_infinite hInfinite)

/-- On configurations with finitely many points in the region, the number
of ordered distinct tuples is the descending factorial of the point count. -/
theorem sumDistinctPoints_region_eq_descFactorial (T : Finset ℝ) (A : Set (T × ℝ))
    (L : Ensemble) (n : ℕ) (hL : (regionLabels T A L).Finite) :
    sumDistinctPoints T n L (regionTupleTest T A n) =
      ((regionLabels T A L).ncard.descFactorial n : ℝ≥0∞) := by
  classical
  let S := regionLabels T A L
  let U := regionTuples T A L n
  letI : Fintype S := hL.fintype
  let e : U ≃ (Fin n ↪ S) :=
    { toFun := fun f =>
        ⟨fun i => ⟨f.val i, f.property.2 i⟩,
          fun _ _ h => f.property.1 (congrArg Subtype.val h)⟩
      invFun := fun f =>
        ⟨fun i => (f i).val, ⟨fun _ _ h => f.injective (Subtype.ext h), fun i => (f i).property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype U := Fintype.ofEquiv _ e.symm
  have hU : U.Finite := Set.toFinite U
  rw [sumDistinctPoints_regionTupleTest_eq_count, Measure.count_apply_finite _ hU]
  congr 1
  rw [← Set.ncard_eq_toFinset_card U hU, Set.ncard_eq_toFinset_card' U, Set.toFinset_card,
    Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
    Set.ncard_eq_toFinset_card' S, Set.toFinset_card]

end

end SixVertexJams.Airy
