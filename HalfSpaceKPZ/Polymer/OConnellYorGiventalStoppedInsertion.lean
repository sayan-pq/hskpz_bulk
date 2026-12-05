module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalPairWindow

/-! # Consecutive stopped pair factorization for finite-start insertion -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Full stopped upper paths and the lower terminal row, for a single
finite-start insertion of arbitrary width. -/
@[expose] def oyGiventalStoppedInsertion (T : ℝ≥0) (n : ℕ) (x : Fin (n+1) → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin n → C(ℝ,ℝ)) :
    (Fin (n+1) → C(ℝ,ℝ)) × (Fin n → ℝ) :=
  (fun i ↦ oyPathWindowStop T (oyGiventalFiniteInsertion n x y d i),fun i ↦ y i T)

theorem measurable_oyGiventalStoppedInsertion (T : ℝ≥0) (n : ℕ) (x : Fin (n+1) → ℝ) :
    Measurable (fun p : C(ℝ,ℝ) × (Fin n → C(ℝ,ℝ)) ↦ oyGiventalStoppedInsertion T n x p.1 p.2) := by
  have m : Measurable (fun p : C(ℝ,ℝ) × (Fin n → C(ℝ,ℝ)) ↦
      oyGiventalFiniteInsertion n x p.2 p.1) :=
    (continuous_oyGiventalFiniteInsertion n).measurable.comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  exact (Measurable.of_eval fun i ↦ (measurable_oyPathWindowStop T).comp
    ((measurable_pi_apply i).comp m)).prodMk
      (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval _).comp
        ((measurable_pi_apply i).comp measurable_snd))

theorem oyGiventalStoppedInsertion_zero (T : ℝ≥0) (x : Fin 1 → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin 0 → C(ℝ,ℝ)) :
    (oyGiventalStoppedInsertion T 0 x d y).1 0 =
      oyPathWindowStop T (finiteInsertionDriver (x 0) d) := by
  apply oyPathWindowStop_eq
  exact fun s _ ↦ oyGiventalFiniteInsertion_apply_zero x y d 0 s

theorem oyGiventalStoppedInsertion_stop (T : ℝ≥0) (n : ℕ) (x : Fin (n+1) → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin n → C(ℝ,ℝ)) :
    oyGiventalStoppedInsertion T n x (oyPathWindowStop T d) y =
      oyGiventalStoppedInsertion T n x d y := by
  have h₀ : (0:ℝ) ∈ Icc 0 (T:ℝ) := ⟨le_rfl,T.coe_nonneg⟩
  apply Prod.ext
  · funext i
    apply oyPathWindowStop_eq
    exact fun s hs ↦ oyGiventalFiniteInsertion_eq_of_inputs n x y y _ d
      (fun _ _ _ ↦ rfl) (fun t ht ↦ by
        rw [oyPathWindowStop_apply_of_mem T _ ht,oyPathWindowStop_apply_of_mem T _ h₀]) s hs i
  · rfl

theorem oyGiventalStoppedInsertion_driver (T : ℝ≥0) (n : ℕ) (x : Fin (n+1) → ℝ)
    (d d' : C(ℝ,ℝ)) (y : Fin n → C(ℝ,ℝ))
    (h : ∀ s ∈ Icc 0 (T:ℝ), d s-d 0 = d' s-d' 0) :
    oyGiventalStoppedInsertion T n x d y = oyGiventalStoppedInsertion T n x d' y := by
  apply Prod.ext
  · funext i
    apply oyPathWindowStop_eq
    exact fun s hs ↦ oyGiventalFiniteInsertion_eq_of_inputs n x y y d d'
      (fun _ _ _ ↦ rfl) h s hs i
  · rfl

/-- Attach the first observed path and lower endpoint to a stopped
tail observation. -/
@[expose] def oyGiventalJoinWindow (n : ℕ) (u : C(ℝ,ℝ)) (z : ℝ)
    (q : (Fin (n+1) → C(ℝ,ℝ)) × (Fin n → ℝ)) :
    (Fin (n+2) → C(ℝ,ℝ)) × (Fin (n+1) → ℝ) :=
  (Fin.cons u q.1,Fin.cons z q.2)

theorem measurable_oyGiventalJoinWindow (n : ℕ) :
    Measurable (fun p : C(ℝ,ℝ) × ℝ × ((Fin (n+1) → C(ℝ,ℝ)) × (Fin n → ℝ)) ↦
      oyGiventalJoinWindow n p.1 p.2.1 p.2.2) :=
  (Measurable.of_eval fun i ↦ Fin.cases measurable_fst
    (fun j ↦ (measurable_pi_apply j).comp measurable_snd.snd.fst) i).prodMk
    (Measurable.of_eval fun i ↦ Fin.cases measurable_snd.fst
      (fun j ↦ (measurable_pi_apply j).comp measurable_snd.snd.snd) i)

/-- Split the first adjacent correction off an arbitrary finite-start
insertion. The tail sees the first pair's stopped second path. -/
theorem oyGiventalStoppedInsertion_succ (T : ℝ≥0) (n : ℕ) (x : Fin (n+2) → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin (n+1) → C(ℝ,ℝ)) :
    let Q := oyGiventalPairWindow T (x 0) (x 1) d (y 0)
    oyGiventalStoppedInsertion T (n+1) x d y =
      oyGiventalJoinWindow n (Q.1 0) Q.2
        (oyGiventalStoppedInsertion T n (Fin.tail x) (Q.1 1) (Fin.tail y)) := by
  intro Q
  let D := finiteInsertionDriver (x 0) d
  let L := finiteInsertionCorrection D (y 0)
  let e := y 0-L
  let d' := finiteInsertionDriver (x 1) e
  obtain ⟨h₀,h₁⟩ := oyGiventalPairWindow_paths T (x 0) (x 1) d (y 0)
  change Q.1 0 = oyPathWindowStop T (D+L) at h₀
  change Q.1 1 = oyPathWindowStop T d' at h₁
  have hTail : oyGiventalStoppedInsertion T n (Fin.tail x) (Q.1 1) (Fin.tail y) =
      oyGiventalStoppedInsertion T n (Fin.tail x) e (Fin.tail y) := by
    rw [h₁,oyGiventalStoppedInsertion_stop]
    refine oyGiventalStoppedInsertion_driver T n (Fin.tail x) d' e (Fin.tail y) (fun s _ ↦ ?_)
    unfold d'
    rw [finiteInsertionDriver_apply,finiteInsertionDriver_apply]
    ring
  rw [hTail]
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change oyPathWindowStop T (oyGiventalFiniteInsertion (n+1) x y d 0) = Q.1 0
      rw [h₀]
      apply oyPathWindowStop_eq
      exact fun s _ ↦ oyGiventalFiniteInsertion_apply_head n x y d s
    · change oyPathWindowStop T (oyGiventalFiniteInsertion (n+1) x y d j.succ) =
        oyPathWindowStop T (oyGiventalFiniteInsertion n (Fin.tail x) (Fin.tail y) e j)
      apply oyPathWindowStop_eq
      exact fun s _ ↦ oyGiventalFiniteInsertion_apply_tail n x y d j s
  · funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

end HalfSpaceKPZ.Polymer
