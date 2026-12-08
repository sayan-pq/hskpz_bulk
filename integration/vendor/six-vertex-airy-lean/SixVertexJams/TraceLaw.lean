import SixVertexJams.InsertionGeometry

open scoped BigOperators

namespace SixVertexJams.Deletion.Trace

noncomputable section

/-- The zero-based row in which the trace leaves through the right edge. -/
def exitRow {N : ℕ} (T : Trace N) : Fin N :=
  let reachesRight := Finset.univ.filter fun r : Fin N => T.column r.succ = Fin.last N
  reachesRight.min' (by
    have hN : 0 < N := Nat.zero_le _ |>.trans_lt T.startsInside
    let r : Fin N := ⟨N - 1, by omega⟩
    have hlast : r.succ = Fin.last N := Fin.ext (by dsimp [r]; omega)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlast ▸ T.endsAtRight⟩⟩)

theorem exitRow_reachesRight {N : ℕ} (T : Trace N) : T.column T.exitRow.succ = Fin.last N := by
  have h : T.exitRow ∈ Finset.univ.filter (fun r : Fin N => T.column r.succ = Fin.last N) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp h).2

theorem exitRow_le_of_reachesRight {N : ℕ} (T : Trace N) (r : Fin N)
    (h : T.column r.succ = Fin.last N) : T.exitRow ≤ r :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)

theorem after_lt_right_of_before {N : ℕ} (T : Trace N) {r : Fin N} (h : r < T.exitRow) :
    (T.column r.succ).val < N := by
  have hc := (T.column r.succ).isLt
  by_contra! hn
  have hr : T.column r.succ = Fin.last N := Fin.ext (by simp; omega)
  exact h.not_ge (T.exitRow_le_of_reachesRight r hr)

theorem entry_lt_right_at_exit {N : ℕ} (T : Trace N) :
    (T.column T.exitRow.castSucc).val < N := by
  by_cases hz : T.exitRow.val = 0
  · have h0 : T.exitRow.castSucc = 0 := Fin.ext hz
    simpa only [h0] using T.startsInside
  · let r : Fin N := ⟨T.exitRow.val - 1, by have := T.exitRow.isLt; omega⟩
    have hlt : r < T.exitRow := by change T.exitRow.val - 1 < T.exitRow.val; omega
    have heq : r.succ = T.exitRow.castSucc := Fin.ext (by dsimp [r]; omega)
    rw [← heq]
    exact T.after_lt_right_of_before hlt

theorem entry_at_right_of_after {N : ℕ} (T : Trace N) {r : Fin N} (h : T.exitRow < r) :
    T.column r.castSucc = Fin.last N := by
  have hRow : T.exitRow.succ ≤ r.castSucc := by
    change T.exitRow.val + 1 ≤ r.val
    exact Nat.succ_le_of_lt h
  have hMon := T.monotone_column hRow
  rw [exitRow_reachesRight] at hMon
  exact le_antisymm (Fin.le_last _) hMon

/-- The number of horizontal straight vertices in the exit row. -/
def remaining {N : ℕ} (T : Trace N) : ℕ := N - (T.column T.exitRow.castSucc).val - 1

/-- Horizontal displacement in a nonexit row. -/
def stepSize {N : ℕ} (T : Trace N) (r : Fin N) : ℕ :=
  (T.column r.succ).val - (T.column r.castSucc).val

/-- The rows with an ordinary free-walk step strictly before the exit. -/
def beforeExit {N : ℕ} (T : Trace N) : Finset (Fin N) :=
  Finset.univ.filter (· < T.exitRow)

private def prefixSteps {N : ℕ} (cut : Fin (N + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun r => r.val < cut.val

private theorem prefixSteps_succ {N : ℕ} (r : Fin N) :
    prefixSteps r.succ = insert r (prefixSteps r.castSucc) := by
  ext t
  simp only [prefixSteps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  change t.val < r.val + 1 ↔ t = r ∨ t.val < r.val
  rw [Fin.ext_iff]
  omega

/-- The walk position at a bulk cut, with its overshoot clipped to the extra right column. -/
def saturatedColumn {N : ℕ} (T : Trace N) (steps : Fin N → Fin (N + 2)) (cut : Fin (N + 1)) : ℕ :=
  min N ((T.column 0).val + ∑ r ∈ prefixSteps cut, (steps r).val)

/-- A capped independent step sequence has the given east-exiting trace. -/
def Matches {N : ℕ} (T : Trace N) (steps : Fin N → Fin (N + 2)) : Prop :=
  ∀ cut, T.saturatedColumn steps cut = (T.column cut).val

/-- The same saturation written in the one-based column coordinates of the probe. -/
theorem saturatedColumn_eq_walk {N : ℕ} (T : Trace N) (steps : Fin N → Fin (N + 2))
    (cut : Fin (N + 1)) :
    min ((N : ℤ) + 1) ((Probe.Walk.ofSteps fun r => (steps r).val).column T.offset cut) =
      (T.saturatedColumn steps cut : ℤ) + 1 := by
  have hStart : (N : ℤ) - (T.offset : ℤ) = ((T.column 0).val : ℤ) + 1 := by
    unfold offset
    have := T.startsInside
    omega
  unfold Probe.Walk.column Probe.entryColumn
  rw [hStart]
  change min ((N : ℤ) + 1)
      (((T.column 0).val : ℤ) + 1 + ∑ r ∈ prefixSteps cut, ((steps r).val : ℤ)) = _
  rw [← Nat.cast_sum]
  unfold saturatedColumn
  omega

private theorem saturatedColumn_succ {N : ℕ} (T : Trace N) (steps : Fin N → Fin (N + 2)) (r : Fin N) :
    T.saturatedColumn steps r.succ = min N (T.saturatedColumn steps r.castSucc + (steps r).val) := by
  unfold saturatedColumn
  rw [prefixSteps_succ, Finset.sum_insert]
  · omega
  · simp [prefixSteps]

private def matchesStep {N : ℕ} (T : Trace N) (r : Fin N) (d : Fin (N + 2)) : Prop :=
  min N ((T.column r.castSucc).val + d.val) = (T.column r.succ).val

private theorem matches_iff_steps {N : ℕ} (T : Trace N) (steps : Fin N → Fin (N + 2)) :
    T.Matches steps ↔ ∀ r, T.matchesStep r (steps r) := by
  constructor
  · intro h r
    rw [matchesStep, ← h r.castSucc, ← h r.succ, saturatedColumn_succ]
  · intro h cut
    induction cut using Fin.induction with
    | zero => simp [saturatedColumn, prefixSteps, min_eq_right T.startsInside.le]
    | succ r hPrev =>
      rw [saturatedColumn_succ, hPrev]
      exact h r

private theorem matchStep_before {N : ℕ} (T : Trace N) {r : Fin N} (h : r < T.exitRow)
    (d : Fin (N + 2)) : T.matchesStep r d ↔ d.val = T.stepSize r := by
  have hBelow := T.after_lt_right_of_before h
  have hOrder : (T.column r.castSucc).val ≤ (T.column r.succ).val :=
    T.monotone_column (Fin.castSucc_le_succ r)
  unfold matchesStep stepSize
  omega

private theorem matchStep_exit {N : ℕ} (T : Trace N) (d : Fin (N + 2)) :
    T.matchesStep T.exitRow d ↔ T.remaining < d.val := by
  have hBefore := T.entry_lt_right_at_exit
  unfold matchesStep remaining
  rw [exitRow_reachesRight, Fin.val_last]
  omega

private theorem matchStep_after {N : ℕ} (T : Trace N) {r : Fin N} (h : T.exitRow < r)
    (d : Fin (N + 2)) : T.matchesStep r d := by
  have hEntry := T.entry_at_right_of_after h
  have hEnd : T.column r.succ = Fin.last N := by
    apply le_antisymm (Fin.le_last _)
    rw [← hEntry]
    exact T.monotone_column (Fin.castSucc_le_succ r)
  simp [matchesStep, hEntry, hEnd]

/-- Matching the whole trace fixes every pre-exit increment and requires
an overshoot of the remaining distance on the exit step. -/
theorem matches_iff {N : ℕ} (T : Trace N) (steps : Fin N → Fin (N + 2)) :
    T.Matches steps ↔ (∀ r ∈ T.beforeExit, (steps r).val = T.stepSize r) ∧
      T.remaining < (steps T.exitRow).val := by
  rw [matches_iff_steps]
  constructor
  · intro h
    refine ⟨?_, (matchStep_exit T _).mp (h _)⟩
    intro r hr
    exact (matchStep_before T (Finset.mem_filter.mp hr).2 _).mp (h _)
  · rintro ⟨hBefore, hExit⟩ r
    rcases lt_trichotomy r T.exitRow with h | rfl | h
    · exact (matchStep_before T h _).mpr (hBefore r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩))
    · exact (matchStep_exit T _).mpr hExit
    · exact matchStep_after T h _

/-- The free-walk survival probability `P(ω > m)`. -/
def exitSurvival (W : Weights) (lam : ℝ) (m : ℕ) : ℝ :=
  (1 - Real.exp (-rowFreeEnergy W lam)) * Real.exp (-lam * (m : ℝ))

private theorem cappedStepMass_of_le {N : ℕ} (W : Weights) (lam : ℝ) (d : Fin (N + 2))
    (h : d.val ≤ N) : Probe.cappedStepMass W lam N d = stepMass W lam d.val := by
  let j : Fin (N + 1) := ⟨d.val, Nat.lt_succ_of_le h⟩
  have heq : d = j.castSucc := Fin.ext rfl
  rw [heq, Probe.cappedStepMass, Fin.lastCases_castSucc]
  rfl

private theorem sum_cappedStepPrefix {m N : ℕ} (W : Weights) (lam : ℝ) (hm : m ≤ N) :
    (∑ d : Fin (N + 2), if d.val ≤ m then Probe.cappedStepMass W lam N d else 0) =
      ∑ d : Fin (m + 1), stepMass W lam d.val := by
  let emb : Fin (m + 1) ↪ Fin (N + 2) :=
    ⟨fun r => ⟨r.val, by have := r.isLt; omega⟩,
      fun _ _ h => Fin.ext (congrArg (fun d : Fin (N + 2) => d.val) h)⟩
  have heq : (Finset.univ.filter fun d : Fin (N + 2) => d.val ≤ m) = Finset.univ.map emb := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hd
      exact ⟨⟨d.val, Nat.lt_succ_of_le hd⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact Nat.le_of_lt_succ i.isLt
  rw [← Finset.sum_filter, heq, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ =>
    cappedStepMass_of_le W lam (emb i) ((Nat.le_of_lt_succ i.isLt).trans hm)

/-- Clipping at `N+1` preserves the tail probability above any `m ≤ N`. -/
theorem sum_cappedStepMass_survival {m N : ℕ} (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    (hm : m ≤ N) :
    (∑ d : Fin (N + 2), if m < d.val then Probe.cappedStepMass W lam N d else 0) =
      exitSurvival W lam m := by
  have hSplit : (∑ d : Fin (N + 2), if d.val ≤ m then Probe.cappedStepMass W lam N d else 0) +
      (∑ d : Fin (N + 2), if m < d.val then Probe.cappedStepMass W lam N d else 0) = 1 := by
    rw [← Probe.sum_cappedStepMass W hlam N, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.val ≤ m
    · simp [hd, not_lt_of_ge hd]
    · simp [hd, lt_of_not_ge hd]
  rw [sum_cappedStepPrefix W lam hm] at hSplit
  have h := Probe.sum_cappedStepMass W hlam m
  rw [Fin.sum_univ_castSucc] at h
  simp only [Probe.cappedStepMass, Fin.lastCases_castSucc, Fin.lastCases_last] at h
  unfold exitSurvival
  linarith

private def stepMatchMass {N : ℕ} (T : Trace N) (W : Weights) (lam : ℝ) (r : Fin N) : ℝ := by
  classical
  exact ∑ d : Fin (N + 2), if T.matchesStep r d then Probe.cappedStepMass W lam N d else 0

/-- The probability that a sample of capped independent steps follows the trace. -/
def matchingProbability {N : ℕ} (T : Trace N) (W : Weights) (lam : ℝ) : ℝ := by
  classical
  exact ∑ steps : Fin N → Fin (N + 2), if T.Matches steps then Probe.cappedWalkMass W lam N steps else 0

private theorem matchingProbability_eq_prod {N : ℕ} (T : Trace N) (W : Weights) (lam : ℝ) :
    T.matchingProbability W lam = ∏ r, T.stepMatchMass W lam r := by
  classical
  unfold matchingProbability stepMatchMass
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun steps _ => ?_
  by_cases h : T.Matches steps
  · simp only [if_pos h, Probe.cappedWalkMass]
    exact Finset.prod_congr rfl fun r _ => (if_pos ((matches_iff_steps T steps).mp h r)).symm
  · obtain ⟨r, hr⟩ := not_forall.mp (fun hAll => h ((matches_iff_steps T steps).mpr hAll))
    rw [if_neg h]
    exact (Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)).symm

private theorem stepMatchMass_before {N : ℕ} (T : Trace N) (W : Weights) (lam : ℝ) {r : Fin N}
    (h : r < T.exitRow) : T.stepMatchMass W lam r = stepMass W lam (T.stepSize r) := by
  classical
  have hSize : T.stepSize r ≤ N := by
    have := T.after_lt_right_of_before h
    unfold stepSize
    omega
  let e : Fin (N + 2) := ⟨T.stepSize r, by omega⟩
  unfold stepMatchMass
  simp_rw [matchStep_before T h]
  rw [Finset.sum_eq_single e]
  · exact (if_pos rfl).trans (cappedStepMass_of_le W lam e hSize)
  · intro d _ hd
    exact if_neg (fun he => hd (Fin.ext he))
  · exact fun h => (h (Finset.mem_univ e)).elim

private theorem stepMatchMass_exit {N : ℕ} (T : Trace N) (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    T.stepMatchMass W lam T.exitRow = exitSurvival W lam T.remaining := by
  classical
  unfold stepMatchMass
  simp_rw [matchStep_exit T]
  exact sum_cappedStepMass_survival W hlam (by unfold remaining; omega)

private theorem stepMatchMass_after {N : ℕ} (T : Trace N) (W : Weights) {lam : ℝ}
    (hlam : 0 < lam) {r : Fin N} (h : T.exitRow < r) : T.stepMatchMass W lam r = 1 := by
  classical
  unfold stepMatchMass
  simp only [matchStep_after T h, if_true]
  exact Probe.sum_cappedStepMass W hlam N

/-- The probability is the product of the exact pre-exit steps and the
survival factor in the exit row. Post-exit increments have total mass one. -/
theorem matchingProbability_eq {N : ℕ} (T : Trace N) (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    T.matchingProbability W lam = (∏ r ∈ T.beforeExit, stepMass W lam (T.stepSize r)) *
      exitSurvival W lam T.remaining := by
  classical
  rw [matchingProbability_eq_prod]
  calc
    _ = (∏ r : Fin N, if r < T.exitRow then stepMass W lam (T.stepSize r) else 1) *
        (∏ r : Fin N, if r = T.exitRow then exitSurvival W lam T.remaining else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rcases lt_trichotomy r T.exitRow with h | rfl | h
      · simp [h, ne_of_lt h, stepMatchMass_before T W lam h]
      · simp [stepMatchMass_exit T W hlam]
      · simp [not_lt_of_gt h, ne_of_gt h, stepMatchMass_after T W hlam h]
    _ = _ := by rw [← Finset.prod_filter]; simp [beforeExit]

private theorem card_prefixSteps {N : ℕ} (cut : Fin (N + 1)) : (prefixSteps cut).card = cut.val := by
  induction cut using Fin.induction with
  | zero => simp [prefixSteps]
  | succ r ih =>
    rw [prefixSteps_succ, Finset.card_insert_of_notMem (by simp [prefixSteps]), ih]
    rfl

theorem card_beforeExit {N : ℕ} (T : Trace N) : T.beforeExit.card = T.exitRow.val :=
  card_prefixSteps T.exitRow.castSucc

private theorem sum_stepSize_prefix {N : ℕ} (T : Trace N) (cut : Fin (N + 1)) :
    (∑ r ∈ prefixSteps cut, T.stepSize r) = (T.column cut).val - (T.column 0).val := by
  induction cut using Fin.induction with
  | zero => simp [prefixSteps]
  | succ r ih =>
    rw [prefixSteps_succ, Finset.sum_insert (by simp [prefixSteps]), ih]
    have hBefore : (T.column 0).val ≤ (T.column r.castSucc).val := T.monotone_column (Fin.zero_le _)
    have hOrder : (T.column r.castSucc).val ≤ (T.column r.succ).val :=
      T.monotone_column (Fin.castSucc_le_succ r)
    unfold stepSize
    omega

/-- The step lengths before exit and the remaining horizontal vertices
in the exit row add up to the probe offset. -/
theorem sum_stepSize_add_remaining {N : ℕ} (T : Trace N) :
    (∑ r ∈ T.beforeExit, T.stepSize r) + T.remaining = T.offset := by
  change (∑ r ∈ prefixSteps T.exitRow.castSucc, T.stepSize r) + T.remaining = T.offset
  rw [sum_stepSize_prefix]
  have hInside := T.entry_lt_right_at_exit
  have hOrder : (T.column 0).val ≤ (T.column T.exitRow.castSucc).val := T.monotone_column (Fin.zero_le _)
  unfold remaining offset
  omega

/-- Isolated probe weight in the bulk grid, including its exit turn. -/
def isolatedWeight {N : ℕ} (T : Trace N) (W : Weights) : ℝ :=
  (∏ r ∈ T.beforeExit, rowWeight W (T.stepSize r)) * (W.turnRatio * W.straightRatio ^ T.remaining)

private theorem rowFactor_mul_rowWeight (W : Weights) {lam : ℝ} (hlam : 0 < lam) (d : ℕ) :
    (Real.exp (-rowFreeEnergy W lam) / W.straightRatio) * rowWeight W d =
      (W.straightRatio * Real.exp lam) ^ d * stepMass W lam d := by
  rw [rowWeight_eq_stepMass W hlam, Real.exp_neg]
  field_simp [W.straightRatio_pos.ne', (Real.exp_pos (rowFreeEnergy W lam)).ne']

private theorem exitFactor_eq_survival (W : Weights) (lam : ℝ) (m : ℕ) :
    ((1 - Real.exp (-rowFreeEnergy W lam)) / W.turnRatio) * (W.turnRatio * W.straightRatio ^ m) =
      (W.straightRatio * Real.exp lam) ^ m * exitSurvival W lam m := by
  have hExp : Real.exp ((m : ℝ) * lam) * Real.exp (-lam * (m : ℝ)) = 1 := by
    rw [← Real.exp_add, show (m : ℝ) * lam + -lam * (m : ℝ) = 0 by ring, Real.exp_zero]
  calc
    _ = (1 - Real.exp (-rowFreeEnergy W lam)) * W.straightRatio ^ m := by
      field_simp [W.turnRatio_pos.ne']
    _ = W.straightRatio ^ m * (1 - Real.exp (-rowFreeEnergy W lam)) *
          (Real.exp ((m : ℝ) * lam) * Real.exp (-lam * (m : ℝ))) := by rw [hExp, mul_one, mul_comm]
    _ = _ := by rw [exitSurvival, mul_pow, ← Real.exp_nat_mul]; ring

/-- The exact scalar conversion of the isolated probe weight in Step 2 of
Proposition 2.7, before including the factor `U^ℓ`. -/
theorem isolatedWeight_eq_matchingProbability {N : ℕ} (T : Trace N) (W : Weights)
    {lam : ℝ} (hlam : 0 < lam) :
    ((1 - Real.exp (-rowFreeEnergy W lam)) / W.turnRatio) *
      (Real.exp (-rowFreeEnergy W lam) / W.straightRatio) ^ T.exitRow.val * T.isolatedWeight W =
      (W.straightRatio * Real.exp lam) ^ T.offset * T.matchingProbability W lam := by
  let V := Real.exp (-rowFreeEnergy W lam) / W.straightRatio
  let B := W.straightRatio * Real.exp lam
  let F := (1 - Real.exp (-rowFreeEnergy W lam)) / W.turnRatio
  have hProd : V ^ T.exitRow.val * (∏ r ∈ T.beforeExit, rowWeight W (T.stepSize r)) =
      B ^ (∑ r ∈ T.beforeExit, T.stepSize r) * (∏ r ∈ T.beforeExit, stepMass W lam (T.stepSize r)) := by
    calc
      _ = ∏ r ∈ T.beforeExit, V * rowWeight W (T.stepSize r) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, card_beforeExit]
      _ = ∏ r ∈ T.beforeExit, B ^ T.stepSize r * stepMass W lam (T.stepSize r) := by
        exact Finset.prod_congr rfl fun r _ => rowFactor_mul_rowWeight W hlam _
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change F * V ^ T.exitRow.val * T.isolatedWeight W = B ^ T.offset * T.matchingProbability W lam
  rw [matchingProbability_eq T W hlam]
  calc
    _ = (V ^ T.exitRow.val * (∏ r ∈ T.beforeExit, rowWeight W (T.stepSize r))) *
          (F * (W.turnRatio * W.straightRatio ^ T.remaining)) := by unfold isolatedWeight; ring
    _ = (B ^ (∑ r ∈ T.beforeExit, T.stepSize r) * (∏ r ∈ T.beforeExit, stepMass W lam (T.stepSize r))) *
          (B ^ T.remaining * exitSurvival W lam T.remaining) := by
        rw [hProd, exitFactor_eq_survival W lam]
    _ = _ := by rw [← T.sum_stepSize_add_remaining, pow_add]; ring

/-- The proposal-step transform, including the tilted entry factor `U^ℓ`. -/
theorem isolatedWeight_transform {N : ℕ} (T : Trace N) (W : Weights) {lam : ℝ}
    (hlam : 0 < lam) (k : ℝ) :
    (W.straightRatio⁻¹ * Real.exp (-(lam + k))) ^ T.offset *
      (((1 - Real.exp (-rowFreeEnergy W lam)) / W.turnRatio) *
        (Real.exp (-rowFreeEnergy W lam) / W.straightRatio) ^ T.exitRow.val * T.isolatedWeight W) =
      Real.exp (-k * (T.offset : ℝ)) * T.matchingProbability W lam := by
  have hBase : (W.straightRatio⁻¹ * Real.exp (-(lam + k))) * (W.straightRatio * Real.exp lam) =
      Real.exp (-k) := by
    calc
      _ = (W.straightRatio⁻¹ * W.straightRatio) * (Real.exp (-(lam + k)) * Real.exp lam) := by ring
      _ = _ := by
        rw [inv_mul_cancel₀ W.straightRatio_pos.ne', one_mul, ← Real.exp_add,
          show -(lam + k) + lam = -k by ring]
  rw [isolatedWeight_eq_matchingProbability T W hlam, ← mul_assoc, ← mul_pow, hBase,
    ← Real.exp_nat_mul, mul_comm (T.offset : ℝ) (-k)]

end

end SixVertexJams.Deletion.Trace
