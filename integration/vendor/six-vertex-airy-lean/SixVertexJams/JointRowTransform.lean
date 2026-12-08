import SixVertexJams.ProbeBounds

/-!
# The joint row transform

Equation (4.5) is proved for the actual finite configuration law. For
the lower bound, the row attaining the maximum precedes every capped
increment. Keeping only terms with this property recovers the comparison
to the original step transform.
-/

namespace SixVertexJams.Probe

open scoped BigOperators
open Filter

noncomputable section

/-- The numerator of the joint row-height moment in §4.1. -/
def jointRowTransform (W : Weights) (n : ℕ) (k h : ℝ) : ℝ :=
  ∑ σ : Configuration (n + 1), σ.probability W *
    ∑ r : Fin (n + 1), Real.exp (k * (exitPosition σ r : ℝ) + h * (r.val : ℝ))

/-- The normalized joint log moment of the uniformly sampled entry row. -/
def jointRowLogMoment (W : Weights) (n : ℕ) (k h : ℝ) : ℝ :=
  Real.log (jointRowTransform W n k h / (n + 1 : ℝ)) / (n + 1 : ℝ)

private def maskedStepFactor {N : ℕ} (k : ℝ) (r i : Fin N) (d : Fin (N + 2)) : ℝ :=
  if i < r then
    if d = Fin.last (N + 1) then 0 else Real.exp (-k * (d.val : ℝ))
  else 1

private def maskedPrefixFactor {N : ℕ} (k : ℝ) (r : Fin N) (steps : Fin N → Fin (N + 2)) : ℝ :=
  ∏ i, maskedStepFactor k r i (steps i)

private theorem maskedPrefixFactor_nonneg {N : ℕ} (k : ℝ) (r : Fin N)
    (steps : Fin N → Fin (N + 2)) : 0 ≤ maskedPrefixFactor k r steps := by
  unfold maskedPrefixFactor
  refine Finset.prod_nonneg fun i _ => ?_
  unfold maskedStepFactor
  split_ifs <;> positivity

private theorem walk_displacement_priorSteps {N : ℕ} (steps : Fin N → Fin (N + 2)) (r : Fin N) :
    (Walk.ofSteps fun i => (steps i).val).displacement r.castSucc =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i < r), ((steps i).val : ℤ) := by
  rfl

private theorem maskedPrefixFactor_eq {N : ℕ} (k : ℝ) (r : Fin N) (steps : Fin N → Fin (N + 2))
    (h : ∀ i < r, steps i ≠ Fin.last (N + 1)) :
    maskedPrefixFactor k r steps =
      Real.exp (-k * ((Walk.ofSteps fun i => (steps i).val).displacement r.castSucc : ℝ)) := by
  rw [walk_displacement_priorSteps]
  push_cast
  rw [Finset.mul_sum, Real.exp_sum, Finset.prod_filter]
  unfold maskedPrefixFactor
  exact Finset.prod_congr rfl fun i _ => by
    by_cases hi : i < r
    · simp [maskedStepFactor, hi, h i hi]
    · simp [maskedStepFactor, hi]

private theorem maskedStepSum_le {N : ℕ} (W : Weights) {lam k : ℝ}
    (hlam : 0 < lam) (hk : 0 ≤ k) (r i : Fin N) :
    ∑ d : Fin (N + 2), cappedStepMass W lam N d * maskedStepFactor k r i d ≤
      if i < r then Real.exp (stepLogTransform W lam k) else 1 := by
  by_cases hi : i < r
  · let a (d : ℕ) := Real.exp (-k * (d : ℝ)) * stepMass W lam d
    have hA : HasSum a (Real.exp (stepLogTransform W lam k)) :=
      hasSum_stepMass_laplace W hlam (by linarith)
    have hle := hA.summable.sum_le_tsum (Finset.range (N + 1))
      (fun d _ => mul_nonneg (Real.exp_nonneg _) (stepMass_pos W hlam _).le)
    rw [hA.tsum_eq] at hle
    rw [if_pos hi, Fin.sum_univ_castSucc]
    simp only [maskedStepFactor, hi, if_true, mul_zero, add_zero, Fin.castSucc_ne_last,
      if_false, cappedStepMass, Fin.lastCases_castSucc, Fin.coe_castSucc]
    rw [← Fin.sum_univ_eq_sum_range a (N + 1)] at hle
    simpa only [a, mul_comm] using hle
  · simp [maskedStepFactor, hi, sum_cappedStepMass W hlam]

private theorem maskedPrefixSum_le {N : ℕ} (W : Weights) {lam k : ℝ}
    (hlam : 0 < lam) (hk : 0 ≤ k) (r : Fin N) :
    ∑ steps : Fin N → Fin (N + 2),
      cappedWalkMass W lam N steps * maskedPrefixFactor k r steps ≤
        Real.exp ((r.val : ℝ) * stepLogTransform W lam k) := by
  unfold cappedWalkMass maskedPrefixFactor
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin N) (d : Fin (N + 2)) =>
    cappedStepMass W lam N d * maskedStepFactor k r i d)]
  have hCard : (Finset.univ.filter fun i : Fin N => i < r).card = r.val := by
    have h : (Finset.univ.filter fun i : Fin N => i < r) = Finset.Iio r := by ext i; simp
    rw [h, Fin.card_Iio]
  calc
    _ ≤ ∏ i : Fin N, if i < r then Real.exp (stepLogTransform W lam k) else 1 := by
      apply Finset.prod_le_prod
      · intro i _
        refine Finset.sum_nonneg fun d _ => mul_nonneg (cappedStepMass_nonneg W hlam N d) ?_
        unfold maskedStepFactor
        split_ifs <;> positivity
      · exact fun i _ => maskedStepSum_le W hlam hk r i
    _ = _ := by rw [← Finset.prod_filter, Finset.prod_const, hCard, ← Real.exp_nat_mul]

set_option maxHeartbeats 800000 in
private theorem maximumTransform_mul_le_rowSum {n : ℕ} (σ : Configuration (n + 1))
    (W : Weights) {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) :
    Real.exp (k * (n + 1 : ℝ)) * maximumTransform σ W lam k _ Finset.univ_nonempty ≤
      ∑ r : Fin (n + 1), Real.exp (k * (exitPosition σ r : ℝ) +
        stepLogTransform W lam k * (r.val : ℝ)) := by
  rw [maximumTransform, Finset.mul_sum]
  calc
    _ ≤ ∑ steps : Fin (n + 1) → Fin (n + 3), cappedWalkMass W lam (n + 1) steps *
        ∑ r : Fin (n + 1), Real.exp (k * (exitPosition σ r : ℝ)) * maskedPrefixFactor k r steps := by
      apply Finset.sum_le_sum
      intro steps _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (cappedWalkMass_nonneg W hlam _ steps)
      let w := Walk.ofSteps fun i => (steps i).val
      obtain ⟨r, hrow⟩ : ∃ r : Fin (n + 1),
          firstContact σ w = (n + 1 : ℤ) - exitPosition σ r + w.displacement r.castSucc :=
        firstContactOffset_attained _ _ _
      have hNo (i : Fin (n + 1)) (hi : i < r) : steps i ≠ Fin.last (n + 2) := by
        have hle : ((steps i).val : ℤ) ≤ w.displacement r.castSucc := by
          rw [show w.displacement r.castSucc = _ from walk_displacement_priorSteps steps r]
          apply Finset.single_le_sum (f := fun j => ((steps j).val : ℤ))
            (fun j _ => by positivity)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hFirst := (firstContact_bounds σ w).2
        have hExit := (exitPosition_bounds σ r).2
        intro he
        rw [he, Fin.val_last] at hle
        omega
      have hTerm : Real.exp (k * (n + 1 : ℝ)) *
          Real.exp (-k * (restrictedContact σ w _ Finset.univ_nonempty : ℝ)) =
        Real.exp (k * (exitPosition σ r : ℝ)) * maskedPrefixFactor k r steps := by
        rw [maskedPrefixFactor_eq k r steps hNo, ← Real.exp_add, ← Real.exp_add]
        change Real.exp (k * (n + 1 : ℝ) + -k * (firstContact σ w : ℝ)) = _
        rw [hrow]
        push_cast
        congr 1
        ring
      rw [hTerm]
      exact Finset.single_le_sum
        (f := fun j : Fin (n + 1) => Real.exp (k * (exitPosition σ j : ℝ)) * maskedPrefixFactor k j steps)
        (fun j _ => mul_nonneg (Real.exp_nonneg _) (maskedPrefixFactor_nonneg k j steps))
        (Finset.mem_univ r)
    _ = ∑ r : Fin (n + 1), Real.exp (k * (exitPosition σ r : ℝ)) *
        ∑ steps : Fin (n + 1) → Fin (n + 3), cappedWalkMass W lam (n + 1) steps *
          maskedPrefixFactor k r steps := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro steps _
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r _
      rw [Real.exp_add, mul_comm (stepLogTransform W lam k)]
      exact mul_le_mul_of_nonneg_left (maskedPrefixSum_le W hlam hk r) (Real.exp_nonneg _)

/-- The two exact finite inequalities of (4.5). -/
theorem jointRowTransform_bounds (W : Weights) (hW : W.admissible) (n : ℕ)
    {lam k : ℝ} (hlam : 0 < lam) (hk : 0 ≤ k) :
    Real.exp (k * (n + 1 : ℝ)) * meanRejectionTransform W n lam k ≤
      jointRowTransform W n k (stepLogTransform W lam k) ∧
    jointRowTransform W n k (stepLogTransform W lam k) ≤
      (n + 1 : ℝ) * Real.exp (k * (n + 2 : ℝ)) * meanRejectionTransform W n lam k := by
  unfold meanRejectionTransform jointRowTransform
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (σ.probability_pos W).le
    exact (mul_le_mul_of_nonneg_left (expRejection_bounds_pos σ W hW hlam hk).2
      (Real.exp_nonneg _)).trans (maximumTransform_mul_le_rowSum σ W hlam hk)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (σ.probability_pos W).le
    calc
      _ ≤ ∑ _r : Fin (n + 1), Real.exp (k * (n + 2 : ℝ)) * expRejectionTransform σ W lam k := by
        apply Finset.sum_le_sum
        intro r _
        have h := mul_le_mul_of_nonneg_left (expRejectionTransform_ge_row σ W hW hlam hk r)
          (Real.exp_nonneg (k * (n + 2 : ℝ)))
        rw [← Real.exp_add] at h
        convert h using 1
        congr 1
        ring
      _ = _ := by simp [mul_assoc]

end

end SixVertexJams.Probe
