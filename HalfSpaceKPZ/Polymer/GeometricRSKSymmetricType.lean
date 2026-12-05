module

public import HalfSpaceKPZ.Polymer.GeometricRSKType

/-! # The diagonal type of symmetric geometric RSK -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem grskTranspose_sweep {n : ℕ} (L : List (Fin n × Fin n)) (w : GRSKRectangle n n) :
    grskTranspose (grskSweep L w) = grskSweep (L.map Prod.swap) (grskTranspose w) := by
  induction L generalizing w with
  | nil => rfl
  | cons p L ih =>
    simp only [grskSweep, List.foldl_cons, List.map_cons]
    exact (ih (grskInsert p.1 p.2 w)).trans (by simp only [grskSweep, grskTranspose_insert]; rfl)

theorem grskTranspose_sweep_of_swap_mem {n : ℕ} (L : List (Fin n × Fin n))
    (hL : L.Pairwise (fun p q ↦ ¬ q ≤ p)) (hmem : ∀ p ∈ L, p.swap ∈ L)
    (w : GRSKRectangle n n) (hw : grskTranspose w = w) :
    grskTranspose (grskSweep L w) = grskSweep L w := by
  have hS : (L.map Prod.swap).Pairwise (fun p q ↦ ¬ q ≤ p) := by
    rw [List.pairwise_map]
    apply hL.imp
    intro p q hp he
    exact hp ⟨he.2, he.1⟩
  have hnodup (U : List (Fin n × Fin n)) (hU : U.Pairwise (fun p q ↦ ¬ q ≤ p)) : U.Nodup := by
    show U.Pairwise (fun p q ↦ p ≠ q)
    apply hU.imp
    intro p q hp he
    subst q
    exact hp le_rfl
  have hperm : (L.map Prod.swap).Perm L := by
    apply (List.perm_ext_iff_of_nodup (hnodup _ hS) (hnodup _ hL)).mpr
    intro q
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact hmem p hp
    · intro hq
      exact List.mem_map.mpr ⟨q.swap, hmem q hq, Prod.swap_swap _⟩
  rw [grskTranspose_sweep L w, hw]
  exact grskSweep_eq_of_linearExtensions _ _ hperm hS hL w

/-- At a diagonal insertion the adjacent diagonals already have symmetric
data. The extra cells from completed rows have column more than one step
above their row. -/
private theorem grskBefore_diagonal_symmetric {n : ℕ} (w : GRSKRectangle n n)
    (hw : grskTranspose w = w) (i : Fin n) (a : Fin n × Fin n)
    (h₁ : -1 ≤ grskDiagonal a) (h₂ : grskDiagonal a ≤ 1) :
    grskBefore w (i,i) a.swap = grskBefore w (i,i) a := by
  let L := (grskRowMajor n n).filter (fun q ↦ decide (grskLexLess q (i,i)))
  let R := L.filter (fun q ↦ decide (q ≤ (i,i)))
  have hL : L.Pairwise (fun p q ↦ ¬ q ≤ p) :=
    (pairwise_grskRowMajor n n).sublist (List.filter_sublist ..)
  have hR : R.Pairwise (fun p q ↦ ¬ q ≤ p) := hL.sublist (List.filter_sublist ..)
  have hmem (p : Fin n × Fin n) (hp : p ∈ R) : p.swap ∈ R := by
    obtain ⟨hp', hle⟩ := List.mem_filter.mp hp
    obtain ⟨_, hlex⟩ := List.mem_filter.mp hp'
    have h1 := of_decide_eq_true hle
    have h2 := of_decide_eq_true hlex
    apply List.mem_filter.mpr
    refine ⟨?_, decide_eq_true ⟨h1.2, h1.1⟩⟩
    apply List.mem_filter.mpr
    refine ⟨mem_grskRowMajor _, decide_eq_true ?_⟩
    change p.1 < i ∨ p.1 = i ∧ p.2 < i at h2
    change p.1 ≤ i ∧ p.2 ≤ i at h1
    change p.2 < i ∨ p.2 = i ∧ p.1 < i
    omega
  have hswap : grskDiagonal a.swap = -grskDiagonal a := by
    simp only [grskDiagonal, Prod.fst_swap, Prod.snd_swap]
    omega
  have hkeep (p : Fin n × Fin n) (hp₁ : -1 ≤ grskDiagonal p) (hp₂ : grskDiagonal p ≤ 1) :
      grskSweep L w p = grskSweep R w p := by
    apply grskSweep_filter_of_off_diagonal L hL (i,i) p _ w
    intro q hq h
    have he := of_decide_eq_true (List.mem_filter.mp hq).2
    change q.1 < i ∨ q.1 = i ∧ q.2 < i at he
    change ¬ (q.1 ≤ i ∧ q.2 ≤ i) at h
    unfold grskDiagonal at hp₁ hp₂ ⊢
    omega
  change grskSweep L w a.swap = grskSweep L w a
  rw [hkeep a h₁ h₂, hkeep a.swap (by omega) (by omega)]
  exact congrFun (grskTranspose_sweep_of_swap_mem R hR hmem w hw) a

/-- Alternating sum of the output diagonal logarithms, starting with the
southeast corner. -/
@[expose] noncomputable def grskAlternatingLog {n : ℕ} (T : GRSKRectangle n n) (i : Fin n) : ℝ :=
  ∑ r ∈ Finset.range (i.val + 1), (-1 : ℝ) ^ r * Real.log (T (grskDiagonalCell i i r)).val

private theorem sum_alternating_neighbors (b : ℕ → ℝ) (k : ℕ) :
    (∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * (b r + b (r + 1))) =
      b 0 - (-1 : ℝ) ^ k * b k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem sum_alternating_succ (b : ℕ → ℝ) (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * b r) =
      b 0 - ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * b (r + 1) := by
  rw [Finset.sum_range_succ', pow_zero, one_mul]
  simp_rw [pow_succ, mul_neg_one, neg_mul]
  rw [Finset.sum_neg_distrib]
  ring

private theorem grskAlternatingLog_insert {n : ℕ} (w : GRSKRectangle n n)
    (hw : grskTranspose w = w) (i : Fin n) :
    let u := grskBefore w (i,i)
    grskAlternatingLog (grskInsert i i u) i =
      Real.log (w (i,i)).val +
      (∑ r ∈ Finset.range i.val, (-1 : ℝ) ^ r *
        Real.log (u (grskDiagonalCell i i (r + 1))).val) +
      (1 - (-1 : ℝ) ^ i.val) * Real.log 2 := by
  let u := grskBefore w (i,i)
  let d (r : ℕ) := grskDiagonalCell i i r
  let N (r : ℕ) := (previousIndex (d r).1, (d r).2)
  let S (r : ℕ) := grskIncoming u (d r).1 (d r).2
  let b (r : ℕ) := if r < i.val then Real.log (u (N r)).val else -Real.log 2
  have hd₀ : d 0 = (i,i) := by
    apply Prod.ext <;> apply Fin.ext <;> exact Nat.sub_zero _
  have hb (r : ℕ) (hr : r < i.val) : b r = Real.log (u (N r)).val := ite_eq_left hr
  have hblast : b i.val = -Real.log 2 := ite_eq_right (lt_irrefl _)
  have hsame (r : ℕ) (hr : r < i.val) :
      u ((d r).1, previousIndex (d r).2) = u (N r) := by
    have hd : grskDiagonal (N r) = -1 := by
      change ((i.val - r - 1 : ℕ) : ℤ) - ((i.val - r : ℕ) : ℤ) = -1
      omega
    exact grskBefore_diagonal_symmetric w hw i (N r) (by omega) (by omega)
  have hlogS (r : ℕ) (hr : r ≤ i.val) : Real.log (S r) = Real.log 2 + b r := by
    rcases lt_or_eq_of_le hr with hlt | rfl
    · have hz₁ : (d r).1.val ≠ 0 := show i.val - r ≠ 0 by omega
      have hz₂ : (d r).2.val ≠ 0 := hz₁
      have hS : S r = 2 * (u (N r)).val := by
        unfold S
        rw [grskIncoming, ite_eq_right hz₁, ite_eq_right hz₂, hsame r hlt]
        change (u (N r)).val + (u (N r)).val = 2 * (u (N r)).val
        ring
      rw [hS, hb r hlt, Real.log_mul (by norm_num) (u (N r)).property.ne']
    · have hz₁ : (d i.val).1.val = 0 := Nat.sub_self _
      have hz₂ : (d i.val).2.val = 0 := hz₁
      simp only [S, grskIncoming, hz₁, hz₂, ite_true, Real.log_one, hblast, add_neg_cancel]
  have h0 : Real.log (grskInsert i i u (d 0)).val =
      Real.log (w (i,i)).val + Real.log 2 + b 0 := by
    rw [hd₀, grskInsert_se, Real.log_mul (u (i,i)).property.ne' (grskIncoming_pos u i i).ne',
      show u (i,i) = w (i,i) from grskBefore_input w _]
    have hb₀ := hlogS 0 (Nat.zero_le _)
    change Real.log (grskIncoming u (d 0).1 (d 0).2) = Real.log 2 + b 0 at hb₀
    rw [hd₀] at hb₀
    rw [hb₀]
    ring
  have hf (r : ℕ) (hr : r < i.val) :
      Real.log (grskInsert i i u (d (r + 1))).val =
        b r + b (r + 1) - Real.log (u (d (r + 1))).val := by
    have hbound : r + 1 ≤ min i.val i.val := by omega
    have hupdate := grskInsert_existing_diagonal u i i hbound
    change (grskInsert i i u (d (r + 1))).val =
      (u (N r)).val * (u ((d r).1, previousIndex (d r).2)).val * S (r + 1) /
        ((u (d (r + 1))).val * S r) at hupdate
    rw [hupdate, hsame r hr]
    have hN : (u (N r)).val ≠ 0 := (u (N r)).property.ne'
    have hA : (u (d (r + 1))).val ≠ 0 := (u (d (r + 1))).property.ne'
    have hS (r : ℕ) : S r ≠ 0 := (grskIncoming_pos u _ _).ne'
    rw [Real.log_div (mul_ne_zero (mul_ne_zero hN hN) (hS _)) (mul_ne_zero hA (hS _)),
      Real.log_mul (mul_ne_zero hN hN) (hS _), Real.log_mul hN hN,
      Real.log_mul hA (hS _), hlogS r hr.le, hlogS (r + 1) hr, hb r hr]
    ring
  change grskAlternatingLog (grskInsert i i u) i = _
  unfold grskAlternatingLog
  rw [sum_alternating_succ]
  change Real.log (grskInsert i i u (d 0)).val -
    (∑ r ∈ Finset.range i.val, (-1 : ℝ) ^ r * Real.log (grskInsert i i u (d (r + 1))).val) = _
  rw [h0, Finset.sum_congr rfl (fun r hr ↦ congrArg ((-1 : ℝ) ^ r * ·) (hf r (Finset.mem_range.mp hr)))]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, sum_alternating_neighbors, hblast]
  ring

private theorem diagonal_parity_increment (k : ℕ) :
    (1 - (-1 : ℝ) ^ k) = 2 * (((k + 1) / 2 : ℕ) : ℝ) - 2 * ((k / 2 : ℕ) : ℝ) := by
  rcases Nat.even_or_odd k with h | h
  · rw [Even.neg_one_pow h]
    obtain ⟨a, ha⟩ := h
    have he : (k + 1) / 2 = k / 2 := by omega
    rw [he, sub_self, sub_self]
  · rw [Odd.neg_one_pow h]
    obtain ⟨a, ha⟩ := h
    have he : (k + 1) / 2 = k / 2 + 1 := by omega
    rw [he, Nat.cast_add, Nat.cast_one]
    ring

private noncomputable def grskInputDiagonalLog {n : ℕ} (w : GRSKRectangle n n) (r : ℕ) : ℝ :=
  if hr : r < n then Real.log (w (⟨r, hr⟩, ⟨r, hr⟩)).val else 0

private theorem grskAlternatingLog_prefix {n : ℕ} (w : GRSKRectangle n n)
    (hw : grskTranspose w = w) (i : Fin n) :
    grskAlternatingLog (grskPrefix w (i,i)) i =
      (∑ r ∈ Finset.range (i.val + 1), grskInputDiagonalLog w r) +
        2 * (((i.val + 1) / 2 : ℕ) : ℝ) * Real.log 2 := by
  generalize h : i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have hs : grskAlternatingLog (grskPrefix w (i,i)) i =
        grskAlternatingLog (grskInsert i i (grskBefore w (i,i))) i := by
      unfold grskAlternatingLog
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≤ min i.val i.val := by
        simpa only [min_self] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [grskInsert_before_eq_prefix w _ _ (grskDiagonalCell_diagonal i i hr')]
    rw [hs, grskAlternatingLog_insert w hw i, Finset.sum_range_succ,
      diagonal_parity_increment]
    have hwlast : grskInputDiagonalLog w i.val = Real.log (w (i,i)).val :=
      dite_eq_left i.isLt
    rw [← h, hwlast]
    suffices hold :
        (∑ r ∈ Finset.range i.val, (-1 : ℝ) ^ r *
          Real.log (grskBefore w (i,i) (grskDiagonalCell i i (r + 1))).val) =
        (∑ r ∈ Finset.range i.val, grskInputDiagonalLog w r) +
          2 * ((i.val / 2 : ℕ) : ℝ) * Real.log 2 by rw [hold]; ring
    by_cases he : i.val = 0
    · simp [he]
    · let p := previousIndex i
      have hp : p.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
      have hlt : p < i := show i.val - 1 < i.val by omega
      have hprev : grskAlternatingLog (grskPrefix w (p,p)) p =
          (∑ r ∈ Finset.range i.val, grskInputDiagonalLog w r) +
            2 * ((i.val / 2 : ℕ) : ℝ) * Real.log 2 := by
        have h' := ih p.val (by omega) p rfl
        rw [hp] at h'
        exact h'
      rw [← hprev, grskAlternatingLog, hp]
      apply Finset.sum_congr rfl
      intro r hr
      have heq : grskDiagonalCell p p r = grskDiagonalCell i i (r + 1) := by
        apply Prod.ext <;> apply Fin.ext <;>
          change i.val - 1 - r = i.val - (r + 1) <;> omega
      have hdiag : grskDiagonal (grskDiagonalCell p p r) = grskDiagonal (p,p) := by
        apply grskDiagonalCell_diagonal
        have hr' := Finset.mem_range.mp hr
        omega
      have hprevVal := grskBefore_eq_prefix w (p,p) (i,i) _ hdiag (Or.inl hlt) hp.ge hp.ge
      rw [← heq, hprevVal]

/-- The alternating log character of a symmetric diagonal prefix, with the input sum indexed
by the entries of that prefix. -/
theorem grskAlternatingLog_prefix_eq_inputDiagonal {n : ℕ} (w : GRSKRectangle n n)
    (hw : grskTranspose w = w) (i : Fin n) :
    grskAlternatingLog (grskPrefix w (i,i)) i =
      (∑ r : Fin (i.val+1), Real.log (w (Fin.castLE i.isLt r,Fin.castLE i.isLt r)).val) +
        2 * (((i.val+1)/2 : ℕ) : ℝ) * Real.log 2 := by
  rw [grskAlternatingLog_prefix w hw i]
  congr 1
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r < n := (Finset.mem_range.mp hr).trans_le i.isLt
  rw [grskInputDiagonalLog, dite_eq_left hr', dite_eq_left (Finset.mem_range.mp hr)]
  rfl

/-- The alternating output diagonal equals the original diagonal product
in log coordinates, with the symmetric factor (4^{\lfloor n/2floor}). -/
theorem geometricRSKSymmetric_alternating_log {n : ℕ}
    (w : {w : GRSKRectangle (n + 1) (n + 1) // grskTranspose w = w}) :
    grskAlternatingLog (geometricRSKSymmetric (n + 1) w).val (Fin.last n) =
      (∑ i : Fin (n + 1), Real.log (w.val (i,i)).val) +
        2 * (((n + 1) / 2 : ℕ) : ℝ) * Real.log 2 := by
  change grskAlternatingLog (geometricRSKRectangle (n + 1) (n + 1) w.val) (Fin.last n) = _
  rw [← grskPrefix_last, grskAlternatingLog_prefix w.val w.property]
  congr 1
  change (∑ r ∈ Finset.range (n + 1), grskInputDiagonalLog w.val r) = _
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r hr
  rfl

end HalfSpaceKPZ.Polymer
