module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Data.Fintype.Order

/-! # Finite-dimensional probability laws are determined by lower orthants -/

noncomputable section
public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- A lower orthant is measurable on any countable real coordinate space. -/
theorem measurableSet_realPi_Iic {J : Type*} [Countable J] (b : J → ℝ) :
    MeasurableSet (Iic b) := by
  rw [show Iic b = ⋂ j, {x : J → ℝ | x j ≤ b j} by ext x; simp [Pi.le_def]]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply j) measurable_const

private theorem measurableSpace_realPi_eq_generateFrom_Iic {J : Type*} [Finite J] :
    (inferInstance : MeasurableSpace (J → ℝ)) =
      MeasurableSpace.generateFrom (range (Iic : (J → ℝ) → Set (J → ℝ))) := by
  classical
  apply le_antisymm
  · change MeasurableSpace.pi ≤ MeasurableSpace.generateFrom (range (Iic : (J → ℝ) → Set (J → ℝ)))
    rw [MeasurableSpace.pi]
    apply iSup_le
    intro j
    apply Measurable.comap_le
    apply measurable_of_Iic
    intro b
    let a (n : ℕ) (i : J) : ℝ := if i=j then b else n
    have he : (fun x : J → ℝ ↦ x j) ⁻¹' Iic b = ⋃ n, Iic (a n) := by
      ext x
      simp only [mem_preimage,mem_Iic,mem_iUnion,Pi.le_def]
      refine ⟨?_,?_⟩
      · intro hx
        obtain ⟨M,hM⟩ := Finite.bddAbove_range x
        obtain ⟨n,hn⟩ := exists_nat_ge M
        refine ⟨n,fun i ↦ ?_⟩
        by_cases hi : i=j
        · subst i; simpa [a] using hx
        · simpa [a,hi] using (hM (mem_range_self i)).trans hn
      · rintro ⟨n,hn⟩
        simpa [a] using hn j
    rw [he]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom (mem_range_self (a n))
  · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    obtain ⟨b,hb⟩ := hs
    rw [← hb]
    exact measurableSet_realPi_Iic b

/-- Equality on all lower orthants determines a finite Borel measure on a
finite tuple of real coordinates. -/
theorem measure_realPi_eq_of_Iic {J : Type*} [Finite J]
    {μ ν : Measure (J → ℝ)} [IsFiniteMeasure μ]
    (h : ∀ b : J → ℝ, μ (Iic b) = ν (Iic b)) : μ = ν := by
  let A (n : ℕ) : Set (J → ℝ) := Iic (fun _ ↦ (n:ℝ))
  have hA : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨M,hM⟩ := Finite.bddAbove_range x
    obtain ⟨n,hn⟩ := exists_nat_ge M
    exact mem_iUnion.mpr ⟨n,fun i ↦ (hM (mem_range_self i)).trans hn⟩
  have hPi : IsPiSystem (range (Iic : (J → ℝ) → Set (J → ℝ))) := by
    rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _
    refine ⟨fun i ↦ min (b i) (c i),?_⟩
    ext x
    simp only [mem_Iic,Pi.le_def,le_min_iff,mem_inter_iff,forall_and]
  refine Measure.ext_of_generateFrom_of_iUnion _ A measurableSpace_realPi_eq_generateFrom_Iic
    hPi hA (fun n ↦ mem_range_self (fun _ ↦ (n:ℝ))) (fun n ↦ measure_ne_top μ (A n)) ?_
  rintro _ ⟨b,rfl⟩
  exact h b

/-- Lower-orthant probabilities in real form also determine the measure. -/
theorem measure_realPi_eq_of_real_Iic {J : Type*} [Finite J]
    {μ ν : Measure (J → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ b : J → ℝ, μ.real (Iic b) = ν.real (Iic b)) : μ = ν := by
  apply measure_realPi_eq_of_Iic
  intro b
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top ν _)]
    using congrArg ENNReal.ofReal (h b)

end HalfSpaceKPZ.Polymer
