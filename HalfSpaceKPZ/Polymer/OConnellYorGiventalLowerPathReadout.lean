module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankSemigroup
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Restart past and future of an OY ranked path -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

/-- Read the positive-time lower path up to its current time, then stop. -/
@[expose] def oyGiventalLowerPast {n : ℕ} {a : ℝ} (ha : 0 < a)
    (y : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) (i : Fin (n+1)) : C(Ioi (0:ℝ),ℝ) :=
  (y i).comp ⟨fun s ↦ ⟨min a s.val,lt_min ha s.property⟩,
    (continuous_const.min continuous_subtypeVal).subtype_mk _⟩

/-- Use time elapsed since the restart for all future lower values. -/
@[expose] def oyGiventalLowerFuture {n : ℕ} {a : ℝ} (ha : 0 < a)
    (y : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) (i : Fin (n+1)) : C(ℝ,ℝ) :=
  (y i).comp ⟨fun s ↦ ⟨a+max 0 s,add_pos_of_pos_of_nonneg ha (le_max_left _ _)⟩,
    (continuous_const.add (continuous_const.max continuous_id)).subtype_mk _⟩

theorem measurable_oyGiventalLowerPast (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Measurable (oyGiventalLowerPast (n := n) ha) :=
  Measurable.of_eval fun i ↦ (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)

theorem measurable_oyGiventalLowerFuture (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Measurable (oyGiventalLowerFuture (n := n) ha) :=
  Measurable.of_eval fun i ↦ (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)

/-- The finite-start lower law, conditioned on its own stopped past. -/
@[expose] def OYLowerPathRestart (n : ℕ) (ρ : Measure (Fin (n+1) → C(Ioi (0:ℝ),ℝ)))
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) : Prop :=
  ∀ {a : ℝ} (ha : 0 < a),
    ρ.map (fun p ↦ (oyGiventalLowerPast ha p,oyGiventalLowerFuture ha p)) =
      (ρ.map (oyGiventalLowerPast ha)).compProd
        (P.comap (fun p (i : Fin (n+1)) ↦ p i ⟨a,ha⟩)
          (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)))

/-- The lower OY row has the finite-start law after conditioning on its past. -/
@[expose] def ActualOYLowerPathRestart (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) : Prop :=
  OYLowerPathRestart n (oyRankedPathLaw n 1) P

end HalfSpaceKPZ.Polymer
