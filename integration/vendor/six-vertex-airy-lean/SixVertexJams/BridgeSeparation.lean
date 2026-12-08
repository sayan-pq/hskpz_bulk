import SixVertexJams.MultiBridgeInteraction

namespace SixVertexJams.RowBridge

open scoped BigOperators

noncomputable section

/-- Clearance at every row actually read by an interaction factor. -/
structure StrictInteractionGaps {m n B : ℕ} (o : ℤ) (D : Data m n B) (x : Array m n B) : Prop where
  order : ∀ (j : Fin m) (t : Fin (n + 1)), column o (x (j.succ, t)) < column o (x (j.castSucc, t))
  stagger : ∀ (j : Fin m) (t : Fin n), column o (x (j.succ, t.succ)) < column o (x (j.castSucc, t.castSucc))
  lowerOrder : ∀ (t : Fin (n + 1)) y, D.lower.orderAt t = some y → y < column o (x (Fin.last m, t))
  upperOrder : ∀ (t : Fin (n + 1)) y, D.upper.orderAt t = some y → column o (x (0, t)) < y
  lowerContact : ∀ (t : Fin n) y, D.lower.lowerContactAt t = some y → y < column o (x (Fin.last m, t.castSucc))
  upperContact : ∀ (t : Fin n) y, D.upper.upperContactAt t = some y → column o (x (0, t.succ)) < y

/-- Strict geometric separation gives acceptance one, for arbitrary masks. -/
theorem interactionWeight_eq_one_of_strictGaps {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (x : Array m n B) (h : StrictInteractionGaps o D x) :
    interactionWeight W o D x = 1 := by
  unfold interactionWeight
  apply Finset.prod_eq_one
  intro k _
  cases k with
  | start | finish | step => rfl
  | order j t =>
    change contactPair 0 (column o (x (j.succ, t))) (column o (x (j.castSucc, t))) = 1
    simp [contactPair, h.order j t]
  | contact j t =>
    change contactKernel W (column o (x (j.castSucc, t.castSucc)) - column o (x (j.succ, t.succ))) = 1
    simp [contactKernel_eq_contactPair, contactPair, h.stagger j t]
  | lowerOrder t =>
    change factorWeight W o D (.lowerOrder t) x = 1
    cases ht : D.lower.orderAt t with
    | none => simp only [factorWeight, ht]; rfl
    | some y => simp only [factorWeight, ht]
                change contactPair 0 y (column o (x (Fin.last m, t))) = 1
                exact if_pos (h.lowerOrder t y ht)
  | upperOrder t =>
    change factorWeight W o D (.upperOrder t) x = 1
    cases ht : D.upper.orderAt t with
    | none => simp only [factorWeight, ht]; rfl
    | some y => simp only [factorWeight, ht]
                change contactPair 0 (column o (x (0, t))) y = 1
                exact if_pos (h.upperOrder t y ht)
  | lowerContact t =>
    change factorWeight W o D (.lowerContact t) x = 1
    cases ht : D.lower.lowerContactAt t with
    | none => simp only [factorWeight, ht]; rfl
    | some y => simp only [factorWeight, ht]
                change contactPair W.contactFactor y (column o (x (Fin.last m, t.castSucc))) = 1
                exact if_pos (h.lowerContact t y ht)
  | upperContact t =>
    change factorWeight W o D (.upperContact t) x = 1
    cases ht : D.upper.upperContactAt t with
    | none => simp only [factorWeight, ht]; rfl
    | some y => simp only [factorWeight, ht]
                change contactPair W.contactFactor (column o (x (0, t.succ))) y = 1
                exact if_pos (h.upperContact t y ht)

/-- The common centering and diffusive scaling used in Section 6.1. -/
def rescaleColumn (a v R : ℝ) {n : ℕ} (t : Fin (n + 1)) (c : ℤ) : ℝ :=
  ((c : ℝ) - a - v * t.val) / R

private theorem rescaleColumn_lt_of_gap {n : ℕ} {a v R gap : ℝ} (hR : 0 < R)
    {t : Fin (n + 1)} {c d : ℤ} (hgap : 0 < gap)
    (h : rescaleColumn a v R t c + gap ≤ rescaleColumn a v R t d) : c < d := by
  have h' : rescaleColumn a v R t c < rescaleColumn a v R t d := by linarith
  unfold rescaleColumn at h'
  have hh := (div_lt_div_iff_of_pos_right hR).mp h'
  exact_mod_cast (show (c : ℝ) < (d : ℝ) by linarith only [hh])

private theorem rescaleColumn_stagger_lt_of_gap {n : ℕ} {a v R gap : ℝ} (hR : 0 < R)
    {t : Fin n} {c d : ℤ}
    (hTrend : v < R * gap)
    (h : rescaleColumn a v R t.succ c + gap ≤ rescaleColumn a v R t.castSucc d) : c < d := by
  have heq : rescaleColumn a v R t.succ c + gap =
      ((c : ℝ) - a - v * (t.val + 1 : ℝ) + R * gap) / R := by
    unfold rescaleColumn
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [heq] at h
  unfold rescaleColumn at h
  have h' := (div_le_div_iff_of_pos_right hR).mp h
  change (c : ℝ) - a - v * ((t.val : ℝ) + 1) + R * gap ≤
    (d : ℝ) - a - v * (t.val : ℝ) at h'
  exact_mod_cast (show (c : ℝ) < (d : ℝ) by linarith only [h', hTrend])

/-- A strict continuum-size margin is adequate for the staggered lattice
factors when nearby normalized samples and the per-row trend are small. -/
theorem strictInteractionGaps_of_scaled_margins {m n B : ℕ} (o : ℤ) (D : Data m n B)
    (x : Array m n B) {a v R gap : ℝ} (hR : 0 < R) (hgap : 0 < gap) (hTrend : v < R * gap)
    (hPaths : ∀ (j : Fin m) (t : Fin (n + 1)),
      rescaleColumn a v R t (column o (x (j.succ, t))) + 2 * gap ≤
        rescaleColumn a v R t (column o (x (j.castSucc, t))))
    (hLower : D.lower ≠ Wall.absent n → ∀ t : Fin (n + 1),
      rescaleColumn a v R t (D.lower.height t) + 2 * gap ≤
        rescaleColumn a v R t (column o (x (Fin.last m, t))))
    (hUpper : D.upper ≠ Wall.absent n → ∀ t : Fin (n + 1),
      rescaleColumn a v R t (column o (x (0, t))) + 2 * gap ≤
        rescaleColumn a v R t (D.upper.height t))
    (hMove : ∀ (j : Fin (m + 1)) (t : Fin n),
      rescaleColumn a v R t.succ (column o (x (j, t.succ))) ≤
        rescaleColumn a v R t.castSucc (column o (x (j, t.castSucc))) + gap)
    (hLowerMove : D.lower ≠ Wall.absent n → ∀ t : Fin n,
      rescaleColumn a v R t.succ (D.lower.height t.succ) ≤
        rescaleColumn a v R t.castSucc (D.lower.height t.castSucc) + gap) :
    StrictInteractionGaps o D x := by
  constructor
  · intro j t
    exact rescaleColumn_lt_of_gap hR hgap (by linarith only [hPaths j t, hgap])
  · intro j t
    exact rescaleColumn_stagger_lt_of_gap hR hTrend (by
      linarith only [hPaths j t.castSucc, hMove j.succ t])
  · intro t y hy
    have hNot : D.lower ≠ Wall.absent n := by
      intro h
      rw [h] at hy
      cases hy
    have hY : D.lower.height t = y := by
      unfold Wall.orderAt at hy
      split at hy
      · exact Option.some.inj hy
      · cases hy
    rw [← hY]
    exact rescaleColumn_lt_of_gap hR hgap (by linarith only [hLower hNot t, hgap])
  · intro t y hy
    have hNot : D.upper ≠ Wall.absent n := by
      intro h
      rw [h] at hy
      cases hy
    have hY : D.upper.height t = y := by
      unfold Wall.orderAt at hy
      split at hy
      · exact Option.some.inj hy
      · cases hy
    rw [← hY]
    exact rescaleColumn_lt_of_gap hR hgap (by linarith only [hUpper hNot t, hgap])
  · intro t y hy
    have hNot : D.lower ≠ Wall.absent n := by
      intro h
      rw [h] at hy
      cases hy
    have hY : D.lower.height t.succ = y := by
      unfold Wall.lowerContactAt at hy
      split at hy
      · exact Option.some.inj hy
      · cases hy
    rw [← hY]
    exact rescaleColumn_stagger_lt_of_gap hR hTrend (by
      linarith only [hLower hNot t.castSucc, hLowerMove hNot t])
  · intro t y hy
    have hNot : D.upper ≠ Wall.absent n := by
      intro h
      rw [h] at hy
      cases hy
    have hY : D.upper.height t.castSucc = y := by
      unfold Wall.upperContactAt at hy
      split at hy
      · exact Option.some.inj hy
      · cases hy
    rw [← hY]
    exact rescaleColumn_stagger_lt_of_gap hR hTrend (by
      linarith only [hUpper hNot t.castSucc, hMove 0 t])

/-- Every forbidden interaction forces zero weight by the exact lattice
support criterion. This applies in particular when an active same-row
ordering factor witnesses a strict crossing. -/
theorem weight_eq_zero_of_crossing {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (x : Array m n B) (k : Factor m n) (h : ¬factorAllows o D k x) :
    weight W o D x = 0 :=
  le_antisymm (le_of_not_gt (fun hW => h ((weight_pos_iff W o D x).mp hW k))) (weight_nonneg W o D x)

end

end SixVertexJams.RowBridge
