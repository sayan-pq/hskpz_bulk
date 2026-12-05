module

public import HalfSpaceKPZ.Polymer.HermiteAiryApproximation
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-! # Finite ordered line observations from upper-ray counts -/

noncomputable section
public section

open Finset MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- The number of labelled points strictly above a threshold. -/
@[expose] def configurationAboveCount {n : ℕ} (x : Fin n → ℝ) (b : ℝ) : ℕ :=
  (univ.filter fun i ↦ b < x i).card

/-- All line heights in descending order, including ties. -/
@[expose] def orderedConfiguration {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sortDesc x

theorem antitone_orderedConfiguration {n : ℕ} (x : Fin n → ℝ) : Antitone (orderedConfiguration x) :=
  Tuple.antitone_sortDesc x

theorem configurationAboveCount_equiv {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (σ : Equiv.Perm (Fin n)) :
    configurationAboveCount (x ∘ σ) b = configurationAboveCount x b := by
  unfold configurationAboveCount
  rw [← card_map σ.toEmbedding]
  congr 1
  ext j
  rw [mem_map_equiv]
  simp only [mem_filter,Finset.mem_univ,true_and,Function.comp_apply,Equiv.apply_symm_apply]

theorem configurationAboveCount_orderedConfiguration {n : ℕ} (x : Fin n → ℝ) (b : ℝ) :
    configurationAboveCount (orderedConfiguration x) b = configurationAboveCount x b :=
  configurationAboveCount_equiv x b (Tuple.sortDesc x)

/-- A zero-based ordered height is at most the threshold precisely when
at most that many points lie strictly above it. -/
theorem orderedConfiguration_le_iff_count {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (b : ℝ) :
    orderedConfiguration x i ≤ b ↔ configurationAboveCount x b ≤ i.val := by
  rw [← configurationAboveCount_orderedConfiguration]
  let y := orderedConfiguration x
  have hy := antitone_orderedConfiguration x
  change y i ≤ b ↔ (univ.filter fun j ↦ b < y j).card ≤ i.val
  constructor
  · intro hb
    rw [← Fin.card_Iio i]
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_Iio]
    have hj' := (mem_filter.mp hj).2
    exact lt_of_not_ge fun h ↦ hj'.not_ge ((hy h).trans hb)
  · intro h
    by_contra! hb
    have hle : (Finset.Iic i).card ≤ (univ.filter fun j ↦ b < y j).card := by
      apply Finset.card_le_card
      intro j hj
      exact mem_filter.mpr ⟨Finset.mem_univ _,hb.trans_le (hy (Finset.mem_Iic.mp hj))⟩
    rw [Fin.card_Iic] at hle
    omega

theorem configurationAboveCount_eq_sum {n : ℕ} (x : Fin n → ℝ) (b : ℝ) :
    configurationAboveCount x b = ∑ j, if b < x j then 1 else 0 := by
  simp only [configurationAboveCount,card_eq_sum_ones,sum_filter]

@[fun_prop]
theorem measurable_configurationAboveCount {n : ℕ} (b : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ configurationAboveCount x b) := by
  simp_rw [configurationAboveCount_eq_sum]
  apply Finset.measurable_fun_sum
  intro j _
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
    measurable_const measurable_const

@[fun_prop]
theorem measurable_orderedConfiguration {n : ℕ} :
    Measurable (orderedConfiguration (n := n)) := by
  apply Measurable.of_eval
  intro i
  apply measurable_of_Iic
  intro b
  have h : (fun x : Fin n → ℝ ↦ orderedConfiguration x i) ⁻¹' Set.Iic b =
      (fun x ↦ configurationAboveCount x b) ⁻¹' Set.Iic i.val := by
    ext x
    exact orderedConfiguration_le_iff_count x i b
  rw [h]
  exact (measurable_configurationAboveCount b) measurableSet_Iic

/-- Arbitrarily many labelled observations may select different ranks
and may refer to the same time. The joint lower orthant is exactly a
joint upper-ray count event. -/
theorem orderedConfiguration_joint_orthant {Ω T J : Type*} [MeasurableSpace Ω] [Countable J]
    {n : ℕ} (μ : Measure Ω) (x : Ω → T → Fin n → ℝ)
    (mx : ∀ t, Measurable (fun ω ↦ x ω t)) (t : J → T) (i : J → Fin n) (b : J → ℝ) :
    (μ.map (fun ω q ↦ orderedConfiguration (x ω (t q)) (i q))).real (Set.Iic b) =
      μ.real {ω | ∀ q, configurationAboveCount (x ω (t q)) (b q) ≤ (i q).val} := by
  have mX : Measurable (fun ω q ↦ orderedConfiguration (x ω (t q)) (i q)) :=
    Measurable.of_eval fun q ↦ (measurable_pi_apply (i q)).comp
      (measurable_orderedConfiguration.comp (mx (t q)))
  have mB : MeasurableSet (Set.Iic b) := by
    rw [show Set.Iic b = ⋂ q, {y : J → ℝ | y q ≤ b q} by ext y; simp [Pi.le_def]]
    exact MeasurableSet.iInter fun q ↦ measurableSet_le (measurable_pi_apply q) measurable_const
  unfold Measure.real
  rw [Measure.map_apply mX mB]
  congr 2
  ext ω
  simp only [Set.mem_preimage,Set.mem_Iic,Pi.le_def,Set.mem_ofPred_eq,orderedConfiguration_le_iff_count]

section CountCells

variable {J C : Type*} [Fintype J] [DecidableEq C]

/-- A finite labelled configuration records a count in each cell. -/
@[expose] def configurationCellCount (label : J → C) (c : C) : ℕ :=
  (univ.filter fun j ↦ label j = c).card

theorem configurationCellCount_eq_sum (label : J → C) (c : C) :
    configurationCellCount label c = ∑ j, if label j = c then 1 else 0 := by
  simp only [configurationCellCount,card_eq_sum_ones,sum_filter]

@[fun_prop]
theorem measurable_configurationCellCount {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSingletonClass C] (label : Ω → J → C) (hl : ∀ j, Measurable (fun ω ↦ label ω j))
    (c : C) : Measurable (fun ω ↦ configurationCellCount (label ω) c) := by
  simp_rw [configurationCellCount_eq_sum]
  apply Finset.measurable_fun_sum
  intro j _
  exact Measurable.ite (show MeasurableSet {ω | label ω j = c} from (hl j) (measurableSet_singleton c))
    measurable_const measurable_const

end CountCells

/-- One common finite partition simultaneously records membership in
any given finite list of upper rays, possibly at repeated times or
different thresholds at the same time. -/
@[expose] def upperRayCell {T Q : Type*} [DecidableEq T] (t : Q → T) (b : Q → ℝ)
    (s : T × ℝ) (q : Q) : Bool :=
  decide (s.1 = t q ∧ b q < s.2)

end HalfSpaceKPZ.Polymer
