import SixVertexJams.ProbeLaw

/-!
# Finite sampling of the probe walk

The independent steps are sampled with their sums above the right boundary
coalesced. Clipping a step after size `N+1` preserves every admissibility
decision and the rejection threshold.
-/

namespace SixVertexJams.Probe

open scoped BigOperators

namespace Walk

private def priorSteps {N : ℕ} (k : Fin (N + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun i => i.val < k.val

/-- The partial sums of the nonnegative steps in Definition 2.4. -/
def ofSteps {N : ℕ} (step : Fin N → ℕ) : Walk N where
  displacement k := ∑ i ∈ priorSteps k, (step i : ℤ)
  start := by simp [priorSteps]
  monotone := by
    intro k l h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2.trans_le h⟩
    · intro i _ _
      positivity

theorem ofSteps_castSucc {N : ℕ} (step : Fin N → ℕ) (r : Fin N) :
    (ofSteps step).displacement r.castSucc = ∑ i ∈ Finset.Iio r, (step i : ℤ) := by
  change (∑ i ∈ priorSteps r.castSucc, (step i : ℤ)) = _
  congr 1
  ext i
  simp only [priorSteps, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.coe_castSucc, Finset.mem_Iio]
  rfl

/-- Saturation at the first step length that exceeds the grid width. -/
def capStep (N d : ℕ) : Fin (N + 2) :=
  ⟨min d (N + 1), (Nat.min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩

private theorem capStep_val_of_le (N d : ℕ) (h : d ≤ N + 1) :
    (capStep N d).val = d := min_eq_left h

private theorem capStep_val_of_gt (N d : ℕ) (h : N + 1 < d) :
    (capStep N d).val = N + 1 := min_eq_right h.le

/-- At each cut the clipped walk is either unchanged, or both entry
columns have already exceeded the right boundary. -/
theorem column_eq_or_exited_of_cap {N : ℕ} (step : Fin N → ℕ) (l : ℕ) (hl : l < N)
    (k : Fin (N + 1)) :
    (ofSteps step).column l k = (ofSteps fun i => (capStep N (step i)).val).column l k ∨
    ((N : ℤ) < (ofSteps step).column l k ∧
      (N : ℤ) < (ofSteps fun i => (capStep N (step i)).val).column l k) := by
  by_cases h : ∃ i ∈ priorSteps k, N + 1 < step i
  · obtain ⟨i, hi, hstep⟩ := h
    have hsum : (step i : ℤ) ≤ ∑ j ∈ priorSteps k, (step j : ℤ) :=
      Finset.single_le_sum (f := fun j : Fin N => (step j : ℤ)) (fun _ _ => by positivity) hi
    have hcap : ((capStep N (step i)).val : ℤ) ≤
        ∑ j ∈ priorSteps k, ((capStep N (step j)).val : ℤ) :=
      Finset.single_le_sum (f := fun j : Fin N => ((capStep N (step j)).val : ℤ))
        (fun _ _ => by positivity) hi
    rw [capStep_val_of_gt N _ hstep] at hcap
    right
    constructor <;> simp only [column, entryColumn, ofSteps] <;> omega
  · left
    simp only [column, entryColumn, ofSteps]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [capStep_val_of_le N _ (le_of_not_gt fun hgt => h ⟨i, hi, hgt⟩)]

theorem occupation_cap {N : ℕ} (step : Fin N → ℕ) (l : ℕ) (hl : l < N) (r c : Fin N) :
    (ofSteps step).occupation l r c =
      (ofSteps fun i => (capStep N (step i)).val).occupation l r c := by
  have hc : (c.val : ℤ) + 1 ≤ N := by have := c.isLt; omega
  unfold occupation
  rcases column_eq_or_exited_of_cap step l hl r.castSucc with hA | ⟨hA, hA'⟩ <;>
    rcases column_eq_or_exited_of_cap step l hl r.succ with hB | ⟨hB, hB'⟩
  · rw [hA, hB]
  · have hlt := hc.trans_lt hB
    have hlt' := hc.trans_lt hB'
    simp [hA, hlt, hlt', hlt.le, hlt'.le, ne_of_gt hlt, ne_of_gt hlt']
  · have hlt := hc.trans_lt hA
    have hlt' := hc.trans_lt hA'
    simp [hB, not_le_of_gt hlt, not_le_of_gt hlt', ne_of_gt hlt, ne_of_gt hlt',
      not_lt_of_ge hlt.le, not_lt_of_ge hlt'.le]
  · have ha := hc.trans_lt hA
    have ha' := hc.trans_lt hA'
    have hb := hc.trans_lt hB
    have hb' := hc.trans_lt hB'
    simp [not_le_of_gt ha, not_le_of_gt ha', ne_of_gt ha, ne_of_gt ha',
      not_lt_of_ge ha.le, not_lt_of_ge ha'.le, ne_of_gt hb, ne_of_gt hb']

theorem accepted_ofSteps_iff_capped {N : ℕ} (σ : Configuration N)
    (step : Fin N → ℕ) (l : ℕ) (mark : Fin N → Fin N → Bool) :
    Accepted σ (ofSteps step) l mark ↔
      Accepted σ (ofSteps fun i => (capStep N (step i)).val) l mark := by
  by_cases hl : l < N
  · have hOc := occupation_cap step l hl
    have hExit (r : Fin N) : ((N : ℤ) < (ofSteps step).column l r.succ) ↔
        ((N : ℤ) < (ofSteps fun i => (capStep N (step i)).val).column l r.succ) := by
      rcases column_eq_or_exited_of_cap step l hl r.succ with e | ⟨h, h'⟩
      · rw [e]
      · exact iff_of_true h h'
    have hEntrance (steps : Fin N → ℕ) : 1 ≤ (ofSteps steps).column l 0 := by
      rw [column, (ofSteps steps).start]
      unfold entryColumn
      omega
    have hAd : Admissible σ (ofSteps step) l ↔
        Admissible σ (ofSteps fun i => (capStep N (step i)).val) l := by
      constructor
      · rintro ⟨_, ⟨r, hr⟩, hc⟩
        exact ⟨hEntrance _, ⟨r, (hExit r).mp hr⟩,
          fun i j => by simpa only [Compatible, Contact, ← hOc i j] using hc i j⟩
      · rintro ⟨_, ⟨r, hr⟩, hc⟩
        exact ⟨hEntrance _, ⟨r, (hExit r).mpr hr⟩,
          fun i j => by simpa only [Compatible, Contact, hOc i j] using hc i j⟩
    unfold Accepted Contact
    rw [hAd]
    simp_rw [hOc]
  · have hEntrance (steps : Fin N → ℕ) : ¬ 1 ≤ (ofSteps steps).column l 0 := by
      rw [column, (ofSteps steps).start]
      unfold entryColumn
      omega
    exact iff_of_false (fun h => hEntrance _ h.1.entrance) (fun h => hEntrance _ h.1.entrance)

theorem firstRejection_ofSteps_eq_capped {n : ℕ} (σ : Configuration (n + 1))
    (step : Fin (n + 1) → ℕ) (mark : Fin (n + 1) → Fin (n + 1) → Bool) :
    firstRejection σ (ofSteps step) mark =
      firstRejection σ (ofSteps fun i => (capStep (n + 1) (step i)).val) mark := by
  have he : {l | ¬ Accepted σ (ofSteps step) l mark} =
      {l | ¬ Accepted σ (ofSteps fun i => (capStep (n + 1) (step i)).val) l mark} := by
    ext l
    exact not_congr (accepted_ofSteps_iff_capped σ step l mark)
  have h := isLeast_rejected σ (ofSteps step) mark
  rw [he] at h
  exact h.unique (isLeast_rejected σ _ mark)

theorem firstContact_ofSteps_eq_capped {n : ℕ} (σ : Configuration (n + 1))
    (step : Fin (n + 1) → ℕ) :
    firstContact σ (ofSteps step) =
      firstContact σ (ofSteps fun i => (capStep (n + 1) (step i)).val) := by
  let walk := ofSteps step
  let clipped := ofSteps fun i => (capStep (n + 1) (step i)).val
  let cost (w : Walk (n + 1)) (r : Fin (n + 1)) :=
    ((n + 1 : ℕ) : ℤ) - exitPosition σ r + w.displacement r.castSucc
  have hb (w : Walk (n + 1)) (r : Fin (n + 1)) : firstContact σ w ≤ cost w r :=
    firstContactOffset_le_row _ _ _ r
  have hMin (w : Walk (n + 1)) : ∃ r, firstContact σ w = cost w r :=
    firstContactOffset_attained _ _ _
  have hEither (r : Fin (n + 1)) :
      cost walk r = cost clipped r ∨ ((n : ℤ) < cost walk r ∧ (n : ℤ) < cost clipped r) := by
    have h := column_eq_or_exited_of_cap step n (Nat.lt_succ_self n) r.castSucc
    change walk.column n r.castSucc = clipped.column n r.castSucc ∨
      (((n + 1 : ℕ) : ℤ) < walk.column n r.castSucc ∧
       ((n + 1 : ℕ) : ℤ) < clipped.column n r.castSucc) at h
    have hr := (exitPosition_bounds σ r).2
    rcases h with h | ⟨h, h'⟩
    · left
      unfold column entryColumn at h
      dsimp [cost]
      omega
    · right
      unfold column entryColumn at h h'
      dsimp [cost]
      omega
  have hSame (r : Fin (n + 1))
      (hSmall : cost walk r ≤ (n : ℤ) ∨ cost clipped r ≤ (n : ℤ)) :
      cost walk r = cost clipped r := by
    rcases hEither r with h | ⟨h, h'⟩
    · exact h
    · omega
  change firstContact σ walk = firstContact σ clipped
  apply le_antisymm
  · obtain ⟨r, hr⟩ := hMin clipped
    rw [hr, ← hSame r (Or.inr (hr ▸ (firstContact_bounds σ clipped).2))]
    exact hb walk r
  · obtain ⟨r, hr⟩ := hMin walk
    rw [hr, hSame r (Or.inl (hr ▸ (firstContact_bounds σ walk).2))]
    exact hb clipped r

end Walk

/-- For the saturated step the last mass is the entire tail `P(ω > N)`. -/
noncomputable def cappedStepMass (W : Weights) (lam : ℝ) (N : ℕ) (d : Fin (N + 2)) : ℝ :=
  Fin.lastCases ((1 - Real.exp (-rowFreeEnergy W lam)) * Real.exp (-lam * (N : ℝ)))
    (fun i : Fin (N + 1) => stepMass W lam i.val) d

theorem sum_cappedStepMass (W : Weights) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∑ d : Fin (N + 2), cappedStepMass W lam N d = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [cappedStepMass, Fin.lastCases_castSucc, Fin.lastCases_last,
    Fin.sum_univ_eq_sum_range]
  have hTail : HasSum (fun j : ℕ => stepMass W lam (j + (N + 1)))
      ((1 - Real.exp (-rowFreeEnergy W lam)) * Real.exp (-lam * (N : ℝ))) := by
    simpa only [Nat.add_assoc] using hasSum_stepMass_tail W hlam N
  have hs := ((hasSum_nat_add_iff (N + 1)).mp hTail).unique (hasSum_stepMass W hlam)
  simpa [add_comm] using hs

/-- Each compressed mass is the sum of the original masses in the
corresponding fiber of the clipping map. -/
theorem cappedStepMass_eq_pushforward (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (x : Fin (N + 2)) :
    cappedStepMass W lam N x =
      ∑' d : ℕ, if Walk.capStep N d = x then stepMass W lam d else 0 := by
  classical
  cases x using Fin.lastCases with
  | last =>
    have hFiber (d : ℕ) : Walk.capStep N d = Fin.last (N + 1) ↔ N + 1 ≤ d := by
      rw [Fin.ext_iff]
      change min d (N + 1) = N + 1 ↔ N + 1 ≤ d
      exact ⟨fun h => h ▸ min_le_left d (N + 1), min_eq_right⟩
    simp_rw [hFiber]
    let f (d : ℕ) := if N + 1 ≤ d then stepMass W lam d else 0
    have hf : Summable f :=
      Summable.of_nonneg_of_le (fun d => by
        dsimp [f]
        split_ifs <;> first | exact (stepMass_pos W hlam d).le | exact le_rfl)
        (fun d => by
          dsimp [f]
          split_ifs <;> first | exact le_rfl | exact (stepMass_pos W hlam d).le)
        (hasSum_stepMass W hlam).summable
    change _ = ∑' d, f d
    rw [← hf.sum_add_tsum_nat_add (N + 1)]
    have hInitial : (∑ d ∈ Finset.range (N + 1), f d) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      exact if_neg (not_le_of_gt (Finset.mem_range.mp hd))
    rw [hInitial, zero_add]
    have hTail (j : ℕ) : f (j + (N + 1)) = stepMass W lam (j + N + 1) := by
      rw [show f (j + (N+1)) = stepMass W lam (j+(N+1)) from if_pos (by omega)]
      rw [Nat.add_assoc]
    simp_rw [hTail]
    simpa only [cappedStepMass, Fin.lastCases_last] using
      (hasSum_stepMass_tail W hlam N).tsum_eq.symm
  | cast b =>
    have hFiber (d : ℕ) : Walk.capStep N d = b.castSucc ↔ d = b.val := by
      rw [Fin.ext_iff]
      change min d (N + 1) = b.val ↔ d = b.val
      have hb : b.val < N + 1 := b.isLt
      by_cases hd : d ≤ N + 1
      · simp [min_eq_left hd]
      · have hd' : d ≠ b.val := by omega
        simp [min_eq_right (le_of_not_ge hd), ne_of_gt hb, hd']
    simp_rw [hFiber]
    rw [tsum_eq_single b.val]
    · simp [cappedStepMass]
    · intro d hd
      simp [hd]

/-- Product mass of the capped independent steps. -/
noncomputable def cappedWalkMass (W : Weights) (lam : ℝ) (N : ℕ)
    (steps : Fin N → Fin (N + 2)) : ℝ :=
  ∏ i, cappedStepMass W lam N (steps i)

theorem sum_cappedWalkMass (W : Weights) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∑ steps : Fin N → Fin (N + 2), cappedWalkMass W lam N steps = 1 := by
  unfold cappedWalkMass
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => sum_cappedStepMass W hlam N

/-- The exact capped-walk version of (2.12), with the same rejection
threshold as the original walk. -/
theorem rejection_transform {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    {lam : ℝ} (hlam : 0 < lam) (q : ℝ) :
    (∑ steps : Fin (n + 1) → Fin (n + 3), cappedWalkMass W lam (n + 1) steps *
      ∑ mark : (Fin (n + 1) × Fin (n + 1)) → Bool,
        markMass W.contactFactor mark *
        q ^ firstRejection σ (Walk.ofSteps fun i => (steps i).val) (fun r c => mark (r, c))) =
    1 - (1 - q) * ∑ l ∈ Finset.range (n + 1),
      q ^ l * ∑ steps : Fin (n + 1) → Fin (n + 3), cappedWalkMass W lam (n + 1) steps *
        acceptanceMass σ (Walk.ofSteps fun i => (steps i).val) l W.contactFactor :=
  rejection_transform_finite_walk σ (fun steps => Walk.ofSteps fun i => (steps i).val)
    (cappedWalkMass W lam (n + 1)) (sum_cappedWalkMass W hlam (n + 1)) W.contactFactor q

theorem cappedStepMass_nonneg (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (d : Fin (N + 2)) : 0 ≤ cappedStepMass W lam N d := by
  cases d using Fin.lastCases with
  | last =>
    simp only [cappedStepMass, Fin.lastCases_last]
    exact mul_nonneg
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (rowFreeEnergy_pos W hlam).le)))
      (Real.exp_nonneg _)
  | cast i =>
    simpa only [cappedStepMass, Fin.lastCases_castSucc] using (stepMass_pos W hlam i.val).le

theorem cappedWalkMass_nonneg (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (steps : Fin N → Fin (N + 2)) : 0 ≤ cappedWalkMass W lam N steps :=
  Finset.prod_nonneg fun i _ => cappedStepMass_nonneg W hlam N (steps i)

/-- Saturation can only increase the Laplace transform for (k≥0). -/
theorem laplace_le_cappedStepMass (W : Weights) {lam k : ℝ} (hlam : 0 < lam)
    (hk : 0 ≤ k) (N : ℕ) :
    Real.exp (stepLogTransform W lam k) ≤
      ∑ d : Fin (N + 2), Real.exp (-k * (d.val : ℝ)) * cappedStepMass W lam N d := by
  let a (d : ℕ) := Real.exp (-k * (d : ℝ)) * stepMass W lam d
  let b := ∑ d ∈ Finset.range (N + 1), a d
  let c := (1 - Real.exp (-rowFreeEnergy W lam)) * Real.exp (-lam * (N : ℝ))
  have hA : HasSum a (Real.exp (stepLogTransform W lam k)) :=
    hasSum_stepMass_laplace W hlam (by linarith)
  have hATail : HasSum (fun j : ℕ => a (j + (N + 1)))
      (Real.exp (stepLogTransform W lam k) - b) := (hasSum_nat_add_iff' _).mpr hA
  have hCTail : HasSum (fun j : ℕ => stepMass W lam (j + (N + 1))) c := by
    simpa only [Nat.add_assoc] using hasSum_stepMass_tail W hlam N
  have hle : Real.exp (stepLogTransform W lam k) - b ≤ Real.exp (-k * (N + 1 : ℝ)) * c := by
    refine hasSum_le (fun i => ?_) hATail (hCTail.mul_left _)
    apply mul_le_mul_of_nonneg_right _ (stepMass_pos W hlam _).le
    apply Real.exp_le_exp.mpr
    have hi : N + 1 ≤ i + (N + 1) := by omega
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hk)
    exact_mod_cast hi
  rw [Fin.sum_univ_castSucc]
  simp only [cappedStepMass, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.coe_castSucc,
    Fin.val_last, Nat.cast_add, Nat.cast_one]
  have he : ∑ i : Fin (N + 1), Real.exp (-k * (i.val : ℝ)) * stepMass W lam i.val = b := by
    exact Fin.sum_univ_eq_sum_range a (N + 1)
  rw [he]
  linarith

theorem laplace_le_cappedDisplacement {N : ℕ} (W : Weights) {lam k : ℝ}
    (hlam : 0 < lam) (hk : 0 ≤ k) (r : Fin N) :
    Real.exp ((r.val : ℝ) * stepLogTransform W lam k) ≤
    ∑ steps : Fin N → Fin (N + 2), cappedWalkMass W lam N steps *
      Real.exp (-k * ((Walk.ofSteps fun i => (steps i).val).displacement r.castSucc : ℝ)) := by
  classical
  let g (i : Fin N) (d : Fin (N + 2)) := if i < r then Real.exp (-k * (d.val : ℝ)) else 1
  have hExp (steps : Fin N → Fin (N + 2)) :
      Real.exp (-k * ((Walk.ofSteps fun i => (steps i).val).displacement r.castSucc : ℝ)) =
        ∏ i, g i (steps i) := by
    simp only [Walk.ofSteps, Walk.priorSteps, Fin.coe_castSucc]
    push_cast
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_filter]
    rfl
  simp_rw [hExp, cappedWalkMass, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin N) (d : Fin (N + 2)) =>
    cappedStepMass W lam N d * g i d)]
  have hCard : (Finset.univ.filter fun i : Fin N => i < r).card = r.val := by
    have hSet : (Finset.univ.filter fun i : Fin N => i < r) = Finset.Iio r := by
      ext i
      simp
    rw [hSet, Fin.card_Iio]
  calc
    _ = ∏ i : Fin N, if i < r then Real.exp (stepLogTransform W lam k) else 1 := by
      rw [← Finset.prod_filter, Finset.prod_const, hCard, ← Real.exp_nat_mul]
    _ ≤ ∏ i : Fin N, ∑ d : Fin (N + 2), cappedStepMass W lam N d * g i d := by
      apply Finset.prod_le_prod₀
      · intro i _
        split_ifs <;> positivity
      · intro i _
        by_cases hi : i < r
        · simpa only [g, hi, if_true, mul_comm] using laplace_le_cappedStepMass W hlam hk N
        · simp [g, hi, sum_cappedStepMass W hlam]

end SixVertexJams.Probe
