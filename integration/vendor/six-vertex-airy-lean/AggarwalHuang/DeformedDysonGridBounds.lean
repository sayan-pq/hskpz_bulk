import AggarwalHuang.DeformedDysonRegionMoments
import AggarwalHuang.AiryGridProbability

/-!
# Factorial moments bound finite Dyson rank-grid errors
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

theorem dysonCountIn_eq_natCard {ι : Type*} [Fintype ι] (S : Set ℝ) (y : ι → ℝ) :
    dysonCountIn S y = Nat.card {i : ι // y i ∈ S} := by
  classical
  rw [dysonCountIn,Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem dysonCountIn_eq_zero_iff {ι : Type*} [Fintype ι] (S : Set ℝ) (y : ι → ℝ) :
    dysonCountIn S y = 0 ↔ ∀ i, y i ∉ S := by
  rw [dysonCountIn_eq_natCard,Finite.card_eq_zero_iff]
  constructor
  · intro h i hi
    exact h.false ⟨i,hi⟩
  · intro h
    exact ⟨fun i => h i.val i.property⟩

theorem hasKPointsIn_iff_le_dysonCountIn {n : ℕ} (y : Fin n → ℝ) (S : Set ℝ) (k : ℕ) :
    hasKPointsIn y S k ↔ k ≤ dysonCountIn S y := by
  rw [dysonCountIn_eq_natCard]
  constructor
  · rintro ⟨f,hf⟩
    let g (i : Fin k) : {j // y j ∈ S} := ⟨f i,hf i⟩
    have hG : Function.Injective g := fun _ _ h => f.injective (congrArg Subtype.val h)
    simpa using Nat.card_le_card_of_injective g hG
  · intro hk
    classical
    let e := (Fintype.equivFin {i : Fin n // y i ∈ S}).symm
    rw [Nat.card_eq_fintype_card] at hk
    let g : Fin k ↪ {i : Fin n // y i ∈ S} := (Fin.castLEEmb hk).trans e.toEmbedding
    exact ⟨g.trans (Function.Embedding.subtype _),fun i => (g i).property⟩

/-- A `k`-point grid event is bounded by the expected number of unordered `k`-subsets of labels. -/
theorem measureReal_dysonMotion_hasKPointsIn_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    (dysonMotionMeasure t ⟨x.val,x.property.monotone⟩).real {y | hasKPointsIn y S k} ≤
      dysonRegionCorrelationIntegral t x.val S k/(k.factorial:ℝ) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  let E : Set (Fin n → ℝ) := {y | hasKPointsIn y S k}
  have hE : MeasurableSet E := measurableSet_hasKPointsIn (measurable_pi_apply) hS k
  rw [← integral_choose_dysonCountIn_deformed ht x hS]
  change μ.real E ≤ _
  have hI : (∫ y, E.indicator (fun _ => (1:ℝ)) y ∂μ) = μ.real E := by
    rw [integral_indicator hE,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  rw [← hI]
  apply integral_mono ((integrable_const _).indicator hE) (integrable_choose_dysonCountIn μ hS k)
  intro y
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    have hk := (hasKPointsIn_iff_le_dysonCountIn y S k).mp hy
    change (1:ℝ) ≤ ((dysonCountIn S y).choose k:ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hk)
  · rw [indicator_of_notMem hy]
    exact Nat.cast_nonneg _

theorem measureReal_dysonMotion_hasKPointsIn_observe_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {f : ℝ → ℝ} (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    (dysonMotionMeasure t ⟨x.val,x.property.monotone⟩).real {y | hasKPointsIn (f ∘ y) S k} ≤
      dysonRegionCorrelationIntegral t x.val (f ⁻¹' S) k/(k.factorial:ℝ) :=
  measureReal_dysonMotion_hasKPointsIn_le ht x (hf hS) k

end
end AggarwalHuang
