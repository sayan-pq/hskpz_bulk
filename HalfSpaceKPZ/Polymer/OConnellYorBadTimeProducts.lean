module

public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A union bound for exceptional coordinates of an overlap time product -/

noncomputable section

public section

open Finset Function MeasureTheory Set
open scoped Classical ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Some time falls in the forbidden set, or some distinct coordinate pair
falls in the forbidden pair set. -/
@[expose] def oyBadTimeTuples {T : Type*} (k : ℕ) (B : Set T) (E : Set (T × T)) :
    Set (Fin k → T) := {q | (∃ i, q i ∈ B) ∨ ∃ i j, i ≠ j ∧ (q i,q j) ∈ E}

private theorem measureReal_pi_one_preimage {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] (n : ℕ) (i : Fin (n+1)) {B : Set T} (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin (n+1) ↦ ν).real (eval i ⁻¹' B) = ν.real B * (ν.real univ)^n := by
  have h := congrArg (fun μ : Measure T ↦ μ B) (Measure.pi_map_eval (fun _ : Fin (n+1) ↦ ν) i)
  rw [Measure.map_apply (measurable_pi_apply i) hB, smul_apply, smul_eq_mul] at h
  rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.add_sub_cancel] at h
  simp only [measureReal_def,h,ENNReal.toReal_mul,ENNReal.toReal_pow,mul_comm]

private theorem map_pi_eval_pair {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] (n : ℕ) (i j : Fin (n+2)) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin (n+2) ↦ ν).map (fun q ↦ (q i,q j)) = (ν univ)^n • (ν.prod ν) := by
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hF := measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) ↦ ν) i
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) ↦ T) i
  let F := Prod.map (id : T → T) (eval l : (Fin (n+1) → T) → T)
  change (Measure.pi fun _ : Fin (n+2) ↦ ν).map (F ∘ e) = _
  rw [← Measure.map_map (measurable_id.prodMap (measurable_pi_apply l)) e.measurable]
  change ((Measure.pi fun _ : Fin (n+2) ↦ ν).map e).map F = _
  rw [hF.map_eq]
  change (ν.prod (Measure.pi fun _ : Fin (n+1) ↦ ν)).map F = _
  rw [← Measure.map_prod_map ν _ measurable_id (measurable_pi_apply l), Measure.map_id,
    Measure.pi_map_eval, Measure.prod_smul_right]
  simp only [prod_const,card_erase_of_mem (mem_univ l),card_univ,Fintype.card_fin,Nat.add_sub_cancel]

private theorem measureReal_pi_pair_preimage {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] (n : ℕ) (i j : Fin (n+2)) (hij : i ≠ j)
    {E : Set (T × T)} (hE : MeasurableSet E) :
    (Measure.pi fun _ : Fin (n+2) ↦ ν).real ((fun q ↦ (q i,q j)) ⁻¹' E) =
      (ν.prod ν).real E * (ν.real univ)^n := by
  have h := congrArg (fun μ : Measure (T × T) ↦ μ E) (map_pi_eval_pair ν n i j hij)
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hE,
    smul_apply, smul_eq_mul] at h
  simp only [measureReal_def,h,ENNReal.toReal_mul,ENNReal.toReal_pow,mul_comm]

/-- The mass of excluded products at a single time is its exceptional mass. -/
theorem measureReal_oyBadTimeTuples_one {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] {B : Set T} (hB : MeasurableSet B) (E : Set (T × T)) :
    (Measure.pi fun _ : Fin 1 ↦ ν).real (oyBadTimeTuples 1 B E) = ν.real B := by
  have h : oyBadTimeTuples 1 B E = eval (0 : Fin 1) ⁻¹' B := by
    ext q
    simp [oyBadTimeTuples,Subsingleton.elim (α := Fin 1) _ 0]
  rw [h,measureReal_pi_one_preimage ν 0 0 hB,pow_zero,mul_one]

/-- In the full product, a one-coordinate exclusion costs one exceptional
mass and a two-coordinate exclusion costs one exceptional pair mass. The
same bound applies to its intersection with any ordered-time constraint. -/
theorem measureReal_oyBadTimeTuples_le {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] (n : ℕ) {B : Set T} (hB : MeasurableSet B)
    {E : Set (T × T)} (hE : MeasurableSet E) :
    (Measure.pi fun _ : Fin (n+2) ↦ ν).real (oyBadTimeTuples (n+2) B E) ≤
      (n+2:ℝ)*(ν.real B*(ν.real univ)^(n+1)) +
      (n+2:ℝ)^2*((ν.prod ν).real E*(ν.real univ)^n) := by
  let μ := Measure.pi fun _ : Fin (n+2) ↦ ν
  let U (i : Fin (n+2)) := (eval i : (Fin (n+2) → T) → T) ⁻¹' B
  let V (i j : Fin (n+2)) := if i = j then ∅ else (fun q : Fin (n+2) → T ↦ (q i,q j)) ⁻¹' E
  have hSet : oyBadTimeTuples (n+2) B E = (⋃ i,U i) ∪ ⋃ i, ⋃ j, V i j := by
    ext q
    simp only [oyBadTimeTuples, mem_ofPred_eq, mem_union, mem_iUnion, U, V, Set.mem_preimage, eval]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨i,j,hij,hq⟩
      exact ⟨i,j,by simp [hij,hq]⟩
    · rintro ⟨i,j,hq⟩
      by_cases h : i=j
      · simp [h] at hq
      · exact ⟨i,j,h,by simpa [h] using hq⟩
  have hV (i j : Fin (n+2)) : μ.real (V i j) ≤ (ν.prod ν).real E*(ν.real univ)^n := by
    by_cases h : i=j
    · simp only [V,ite_eq_left h,measureReal_empty]
      positivity
    · simp only [V,ite_eq_right h]
      exact le_of_eq (measureReal_pi_pair_preimage ν n i j h hE)
  rw [hSet]
  change μ.real ((⋃ i,U i) ∪ ⋃ i, ⋃ j, V i j) ≤ _
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ i, μ.real (U i) := measureReal_iUnion_fintype_le _
      _ = _ := by simp only [μ,U,measureReal_pi_one_preimage ν (n+1) _ hB,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  · calc
      _ ≤ ∑ i, μ.real (⋃ j, V i j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin (n+2), ∑ j : Fin (n+2), μ.real (V i j) :=
        sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin (n+2), ∑ _ : Fin (n+2), (ν.prod ν).real E*(ν.real univ)^n :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hV i j
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
          Nat.cast_ofNat,pow_two,mul_assoc]

end HalfSpaceKPZ.Polymer
