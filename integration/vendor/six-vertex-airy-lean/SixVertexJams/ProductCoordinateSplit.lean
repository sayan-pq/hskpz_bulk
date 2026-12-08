import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prod

namespace SixVertexJams

open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- Insert one coordinate into a product indexed by all other coordinates. -/
def insertProductCoordinate {I X : Type*} [DecidableEq I] (i : I)
    (p : ({j : I // j ≠ i} → X) × X) (j : I) : X :=
  if h : j = i then p.2 else p.1 ⟨j, h⟩

theorem measurable_insertProductCoordinate {I X : Type*} [DecidableEq I] [MeasurableSpace X]
    (i : I) : Measurable (@insertProductCoordinate I X _ i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · simpa only [insertProductCoordinate, dif_pos h] using measurable_snd
  · have hm : Measurable (fun p : ({k : I // k ≠ i} → X) × X => p.1 ⟨j, h⟩) :=
      (measurable_pi_apply (⟨j, h⟩ : {k : I // k ≠ i})).comp measurable_fst
    simpa only [insertProductCoordinate, dif_neg h] using hm

/-- Splitting off a coordinate leaves the product law of the remaining
coordinates independent of that coordinate. -/
theorem infinitePi_insertProductCoordinate {I X : Type*} [DecidableEq I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : I) :
    ((Measure.infinitePi (fun _ : {j : I // j ≠ i} => μ)).prod μ).map (insertProductCoordinate i) =
      Measure.infinitePi (fun _ : I => μ) := by
  classical
  apply Measure.eq_infinitePi (fun _ : I => μ)
  intro s T hT
  let e : (↑(s.erase i) : Type _) ↪ {j : I // j ≠ i} :=
    ⟨fun j => ⟨j.val, Finset.ne_of_mem_erase j.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : {j : I // j ≠ i} => x.val) h)⟩
  let S := (s.erase i).attach.map e
  let last : Set X := if i ∈ s then T i else Set.univ
  have hSet : insertProductCoordinate i ⁻¹' Set.pi (↑s : Set I) T =
      (Set.pi (↑S : Set {j : I // j ≠ i}) (fun j => T j.val)) ×ˢ last := by
    ext p
    simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod]
    constructor
    · intro hp
      constructor
      · intro j hj
        obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hj
        have hs : j.val ∈ s := by
          rw [← hk]
          exact Finset.mem_of_mem_erase k.property
        simpa only [insertProductCoordinate, dif_neg j.property] using hp j.val hs
      · by_cases hi : i ∈ s
        · simpa only [last, if_pos hi, insertProductCoordinate, dif_pos rfl, dite_true, ite_true] using hp i hi
        · simp [last, hi]
    · rintro ⟨hp, hq⟩ j hj
      by_cases hji : j = i
      · subst j
        simpa only [insertProductCoordinate, dif_pos rfl, dite_true, ite_true, last, if_pos hj] using hq
      · have hk : (⟨j, hji⟩ : {j : I // j ≠ i}) ∈ S :=
          Finset.mem_map.mpr ⟨⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩, Finset.mem_attach _ _, rfl⟩
        simpa only [insertProductCoordinate, dif_neg hji] using hp ⟨j, hji⟩ hk
  rw [Measure.map_apply (measurable_insertProductCoordinate i) (MeasurableSet.pi s.countable_toSet (fun j _ => hT j)), hSet,
    Measure.prod_prod]
  have hMeas (j : {j : I // j ≠ i}) (hj : j ∈ S) : MeasurableSet (T j.val) := by
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hj
    exact hT _
  rw [Measure.infinitePi_pi (fun _ : {j : I // j ≠ i} => μ) (s := S)
    (t := fun j => T j.val) hMeas, Finset.prod_map]
  change (∏ j ∈ (s.erase i).attach, μ (T j.val)) * μ last = _
  rw [Finset.prod_attach (s.erase i) (fun j : I => μ (T j))]
  by_cases hi : i ∈ s
  · rw [show last = T i from if_pos hi]
    exact Finset.prod_erase_mul s (fun j => μ (T j)) hi
  · simp [last, hi]

end

end SixVertexJams
