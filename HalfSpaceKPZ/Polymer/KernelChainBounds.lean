module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
import HalfSpaceKPZ.Polymer.BoundaryRenewalBounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Bounds for the spatial sums of kernel chains with a deleted edge -/

public section

open Finset

namespace HalfSpaceKPZ.Polymer

/-- The product of the transitions from the variable sites to the fixed right endpoint. -/
private noncomputable def endingWeight {α : Type*} {n : ℕ}
    (K : Fin n → α → α → ℝ) (j : α) (z : Fin n → α) : ℝ :=
  ∏ e : Fin n, K e (z e) (Fin.snoc (α := fun _ ↦ α) z j e.succ)

private theorem endingWeight_cons {α : Type*} {n : ℕ} (K : Fin (n + 1) → α → α → ℝ)
    (j u : α) (z : Fin n → α) :
    endingWeight K j (Fin.cons u z) =
      K 0 u (Fin.snoc (α := fun _ ↦ α) z j 0) * endingWeight (fun e ↦ K e.succ) j z := by
  rw [endingWeight, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

private theorem coe_cons {α : Type*} {S : Finset α} {n : ℕ} (u : ↥S) (z : Fin n → ↥S) :
    (fun e ↦ ((Fin.cons (α := fun _ ↦ ↥S) u z e : ↥S) : α)) = Fin.cons (u : α) (fun e ↦ (z e : α)) := by
  funext e
  refine Fin.cases ?_ (fun i ↦ ?_) e <;> simp

private theorem sum_endingWeight_le {α : Type*} (S : Finset α) {n : ℕ}
    (K : Fin n → α → α → ℝ) (c : Fin n → ℝ)
    (hK : ∀ e x y, 0 ≤ K e x y) (hc : ∀ e, 0 ≤ c e)
    (hcol : ∀ e y, (∑ x : ↥S, K e x y) ≤ c e) (j : α) :
    (∑ z : Fin n → ↥S, endingWeight K j (fun e ↦ (z e : α))) ≤ ∏ e, c e := by
  induction n with
  | zero =>
    let _ : Unique (Fin 0 → ↥S) :=
      ⟨⟨fun k ↦ Fin.elim0 k⟩, fun _ ↦ funext fun k ↦ Fin.elim0 k⟩
    simp [endingWeight]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ↥S)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Fin.consEquiv_apply, coe_cons, endingWeight_cons, ← Finset.sum_mul]
    rw [Fin.prod_univ_succ]
    calc
      _ ≤ ∑ z : Fin n → ↥S, c 0 *
          endingWeight (fun e ↦ K e.succ) j (fun e ↦ (z e : α)) := by
        apply Finset.sum_le_sum
        intro z _
        exact mul_le_mul_of_nonneg_right (hcol 0 _) (Finset.prod_nonneg fun e _ ↦ hK _ _ _)
      _ = c 0 *
          (∑ z : Fin n → ↥S, endingWeight (fun e ↦ K e.succ) j (fun e ↦ (z e : α))) := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih _ _ (fun e ↦ hK e.succ)
        (fun e ↦ hc e.succ) (fun e ↦ hcol e.succ)) (hc 0)

/-- Product of a chain with its chosen edge omitted. The internal vertices are indexed by
`Fin n`, and the edges by `Fin (n+1)`. -/
noncomputable def deletedEdgeWeight {α : Type*} {n : ℕ} (K : Fin (n + 1) → α → α → ℝ)
    (gap : Fin (n + 1)) (i j : α) (z : Fin n → α) : ℝ :=
  let vertices : Fin (n + 2) → α := Fin.cons i (Fin.snoc (α := fun _ ↦ α) z j)
  ∏ e : Fin (n + 1), if e = gap then 1 else K e (vertices e.castSucc) (vertices e.succ)

private theorem deletedEdgeWeight_zero {α : Type*} {n : ℕ}
    (K : Fin (n + 1) → α → α → ℝ) (i j : α) (z : Fin n → α) :
    deletedEdgeWeight K 0 i j z = endingWeight (fun e ↦ K e.succ) j z := by
  rw [deletedEdgeWeight, Fin.prod_univ_succ]
  simp only [ite_true, one_mul, Fin.succ_ne_zero, ite_false]
  unfold endingWeight
  apply Finset.prod_congr rfl
  intro e _
  simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]

private theorem deletedEdgeWeight_cons_succ {α : Type*} {n : ℕ}
    (K : Fin (n + 2) → α → α → ℝ) (gap : Fin (n + 1)) (i j u : α) (z : Fin n → α) :
    deletedEdgeWeight K gap.succ i j (Fin.cons u z) =
      K 0 i u * deletedEdgeWeight (fun e ↦ K e.succ) gap u j z := by
  rw [deletedEdgeWeight, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
  simp only [(Fin.succ_ne_zero gap).symm, ite_false, Fin.castSucc_zero, Fin.cons_zero,
    Fin.cons_succ, Fin.succ_inj, Fin.castSucc_succ, deletedEdgeWeight]

/-- After deleting a link, each remaining edge points from one fixed endpoint toward the break.
The summed product is bounded by the corresponding row and column caps. -/
theorem sum_deletedEdgeWeight_le {α : Type*} (S : Finset α) {n : ℕ}
    (K : Fin (n + 1) → α → α → ℝ) (c : Fin (n + 1) → ℝ)
    (gap : Fin (n + 1))
    (hK : ∀ e x y, 0 ≤ K e x y) (hc : ∀ e, 0 ≤ c e)
    (hrow : ∀ e, e < gap → ∀ x, (∑ y : ↥S, K e x y) ≤ c e)
    (hcol : ∀ e, gap < e → ∀ y, (∑ x : ↥S, K e x y) ≤ c e)
    (i j : α) :
    (∑ z : Fin n → ↥S, deletedEdgeWeight K gap i j (fun e ↦ (z e : α))) ≤
      ∏ e : Fin (n + 1), if e = gap then 1 else c e := by
  induction n generalizing i with
  | zero =>
    have hgap : gap = 0 := by apply Fin.ext; omega
    subst gap
    rw [Fin.prod_univ_succ]
    simp only [ite_true, Fin.prod_univ_zero, one_mul, deletedEdgeWeight_zero]
    simpa only [Fin.prod_univ_zero] using
      (sum_endingWeight_le S _ _ (fun e ↦ hK e.succ) (fun e ↦ hc e.succ)
        (fun e ↦ hcol e.succ (Fin.succ_pos e)) j)
  | succ n ih =>
    revert hrow hcol
    refine Fin.cases ?_ (fun e ↦ ?_) gap
    · intro _ hcol
      rw [Fin.prod_univ_succ]
      simp only [deletedEdgeWeight_zero, ite_true, Fin.succ_ne_zero, ite_false, one_mul]
      exact sum_endingWeight_le S _ _ (fun e ↦ hK e.succ) (fun e ↦ hc e.succ)
        (fun e ↦ hcol e.succ (Fin.succ_pos e)) j
    · intro hrow hcol
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ↥S)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, coe_cons, deletedEdgeWeight_cons_succ, ← Finset.mul_sum]
      rw [Fin.prod_univ_succ]
      simp only [(Fin.succ_ne_zero e).symm, ite_false, Fin.succ_inj]
      let B := ∏ d : Fin (n + 1), if d = e then 1 else c d.succ
      have hB : 0 ≤ B := Finset.prod_nonneg fun d _ ↦ by split_ifs <;> simp [hc]
      calc
        _ ≤ ∑ u : ↥S, K 0 i u * B := by
          apply Finset.sum_le_sum
          intro u _
          apply mul_le_mul_of_nonneg_left _ (hK ..)
          exact ih _ _ e (fun d ↦ hK d.succ) (fun d ↦ hc d.succ)
            (fun d hd ↦ hrow d.succ (Fin.succ_lt_succ_iff.mpr hd))
            (fun d hd ↦ hcol d.succ (Fin.succ_lt_succ_iff.mpr hd)) u
        _ = (∑ u : ↥S, K 0 i u) * B := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hrow 0 (Fin.succ_pos _) i) hB

/-- A uniform pointwise cap on the deleted edge, combined with all the directional caps. -/
theorem sum_chain_le_of_gap_cap {α : Type*} (S : Finset α) {n : ℕ}
    (K : Fin (n + 1) → α → α → ℝ) (c : Fin (n + 1) → ℝ)
    (gap : Fin (n + 1))
    (hK : ∀ e x y, 0 ≤ K e x y) (hc : ∀ e, 0 ≤ c e)
    (hrow : ∀ e, e < gap → ∀ x, (∑ y : ↥S, K e x y) ≤ c e)
    (hcol : ∀ e, gap < e → ∀ y, (∑ x : ↥S, K e x y) ≤ c e)
    (hgap : ∀ x y, K gap x y ≤ c gap) (i j : α) :
    (∑ z : Fin n → ↥S,
      let vertices : Fin (n + 2) → α :=
        Fin.cons i (Fin.snoc (fun e ↦ (z e : α)) j)
      ∏ e : Fin (n + 1), K e (vertices e.castSucc) (vertices e.succ)) ≤
      c gap * ∏ e : Fin (n + 1), if e = gap then 1 else c e := by
  calc
    _ ≤ ∑ z : Fin n → ↥S, c gap * deletedEdgeWeight K gap i j (fun e ↦ (z e : α)) := by
      apply Finset.sum_le_sum
      intro z _
      dsimp only
      rw [Fin.prod_univ_succAbove _ gap, deletedEdgeWeight, Fin.prod_univ_succAbove _ gap]
      simp only [ite_true, one_mul, Fin.succAbove_ne, ite_false]
      exact mul_le_mul_of_nonneg_right (hgap _ _) (Finset.prod_nonneg fun e _ ↦ hK _ _ _)
    _ = c gap * (∑ z : Fin n → ↥S, deletedEdgeWeight K gap i j (fun e ↦ (z e : α))) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_deletedEdgeWeight_le S K c gap hK hc hrow hcol i j)
      (hc gap)

/-- Sum over fixed-total gap configurations after bounding a longest edge by `C`.
For every other edge, the chosen direction determines which mark is being summed. -/
theorem sum_kernelChains_fixedLength_le_with_caps {α : Type*} (S : Finset α) {n M ℓ : ℕ}
    (D : Finset (Fin (n + 1) → Fin (M + 1)))
    (K : (Fin (n + 1) → Fin (M + 1)) → Fin (n + 1) → Fin (n + 1) → α → α → ℝ)
    (w : Fin (n + 1) → Fin n → Fin (M + 1) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ d ∈ D, (∑ e, (d e : ℕ)) = ℓ) (hK : ∀ d ∈ D, ∀ e j x y, 0 ≤ K d e j x y)
    (hw : ∀ e i v, 0 ≤ w e i v)
    (hrow : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ i, d i ≤ d e) → ∀ i : Fin n,
      e.succAbove i < e → ∀ x, (∑ y : ↥S, K d e (e.succAbove i) x y) ≤ w e i (d (e.succAbove i)))
    (hcol : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ i, d i ≤ d e) → ∀ i : Fin n,
      e < e.succAbove i → ∀ y, (∑ x : ↥S, K d e (e.succAbove i) x y) ≤ w e i (d (e.succAbove i)))
    (hgap : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ i, d i ≤ d e) → ∀ x y, K d e e x y ≤ C)
    (x y : α) (mass : (Fin (n + 1) → Fin (M + 1)) → ℝ) (hmass : ∀ d ∈ D, 0 ≤ mass d)
    (hfit : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ i, d i ≤ d e) → mass d ≤ ∑ z : Fin n → ↥S,
      let vertices : Fin (n + 2) → α := Fin.cons x (Fin.snoc (fun i ↦ (z i : α)) y)
      ∏ j : Fin (n + 1), K d e j (vertices j.castSucc) (vertices j.succ)) :
    (∑ d ∈ D, mass d) ≤ ∑ e : Fin (n + 1), C * ∏ i : Fin n, ∑ v, w e i v := by
  apply sum_gapConfigurations_le_of_longest_with_caps D w mass hC hD hw hmass
  intro d hd e he
  refine (hfit d hd e he).trans ?_
  let caps : Fin (n + 1) → ℝ := e.insertNth C (fun i ↦ w e i (d (e.succAbove i)))
  have hcaps (j : Fin (n + 1)) : 0 ≤ caps j := by
    by_cases hj : j = e
    · subst j
      simpa [caps] using hC
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [caps] using hw e i (d (e.succAbove i))
  have hrow' (j : Fin (n + 1)) (hje : j < e) (a : α) :
      (∑ b : ↥S, K d e j a b) ≤ caps j := by
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hje.ne
    simpa [caps] using hrow d hd e he i hje a
  have hcol' (j : Fin (n + 1)) (hej : e < j) (b : α) :
      (∑ a : ↥S, K d e j a b) ≤ caps j := by
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hej.ne'
    simpa [caps] using hcol d hd e he i hej b
  have hchain := sum_chain_le_of_gap_cap S (K d e) caps e (hK d hd e) hcaps hrow' hcol'
    (by simpa [caps] using hgap d hd e he) x y
  rw [Fin.prod_univ_succAbove _ e] at hchain
  simpa [caps] using hchain

theorem sum_kernelChains_fixedLength_le {α : Type*} (S : Finset α) {n M ℓ : ℕ}
    (D : Finset (Fin (n + 1) → Fin (M + 1)))
    (K : (Fin (n + 1) → Fin (M + 1)) → Fin (n + 1) → Fin (n + 1) → α → α → ℝ)
    (w : Fin n → Fin (M + 1) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ d ∈ D, (∑ e, (d e : ℕ)) = ℓ) (hK : ∀ d ∈ D, ∀ e j x y, 0 ≤ K d e j x y)
    (hw : ∀ i v, 0 ≤ w i v)
    (hrow : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ i, d i ≤ d e) → ∀ i : Fin n,
      e.succAbove i < e → ∀ x, (∑ y : ↥S, K d e (e.succAbove i) x y) ≤ w i (d (e.succAbove i)))
    (hcol : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ i, d i ≤ d e) → ∀ i : Fin n,
      e < e.succAbove i → ∀ y, (∑ x : ↥S, K d e (e.succAbove i) x y) ≤ w i (d (e.succAbove i)))
    (hgap : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ i, d i ≤ d e) → ∀ x y, K d e e x y ≤ C)
    (x y : α) (mass : (Fin (n + 1) → Fin (M + 1)) → ℝ) (hmass : ∀ d ∈ D, 0 ≤ mass d)
    (hfit : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ i, d i ≤ d e) → mass d ≤ ∑ z : Fin n → ↥S,
      let vertices : Fin (n + 2) → α := Fin.cons x (Fin.snoc (fun i ↦ (z i : α)) y)
      ∏ j : Fin (n + 1), K d e j (vertices j.castSucc) (vertices j.succ)) :
    (∑ d ∈ D, mass d) ≤ (n + 1 : ℝ) * C * ∏ i : Fin n, ∑ v, w i v := by
  simpa [mul_assoc] using
    sum_kernelChains_fixedLength_le_with_caps S D K (fun _ ↦ w) hC hD hK (fun _ ↦ hw)
      hrow hcol hgap x y mass hmass hfit

/-- Attach the mark reached by a left-to-right edge before the gap, or the mark left by
an edge after the gap. The deleted edge has no associated mark. -/
@[expose] def directedMarkFactor {α : Type*} {n : ℕ} (gap : Fin (n + 1))
    (W : Fin n → α → ℝ) (e : Fin (n + 1)) (x y : α) : ℝ :=
  if h : e < gap then W (e.castLT (by omega)) y
  else if h : gap < e then W (e.pred (ne_of_gt ((Fin.zero_le gap).trans_lt h))) x
  else 1

theorem directedMarkFactor_gap {α : Type*} {n : ℕ} (gap : Fin (n + 1))
    (W : Fin n → α → ℝ) (x y : α) : directedMarkFactor gap W gap x y = 1 := by
  simp [directedMarkFactor]

/-- Each internal mark is counted once after assigning it to the appropriate edge. -/
theorem prod_directedMarkFactor_eq {α : Type*} {n : ℕ} (gap : Fin (n + 1))
    (W : Fin n → α → ℝ) (i j : α) (z : Fin n → α) :
    (let vertices : Fin (n + 2) → α := Fin.cons i (Fin.snoc (α := fun _ ↦ α) z j)
      ∏ e : Fin (n + 1), directedMarkFactor gap W e (vertices e.castSucc) (vertices e.succ)) =
      ∏ e : Fin n, W e (z e) := by
  dsimp only
  rw [Fin.prod_univ_succAbove _ gap, directedMarkFactor_gap, one_mul]
  apply Finset.prod_congr rfl
  intro e _
  by_cases h : e.castSucc < gap
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [directedMarkFactor, dite_eq_left h, Fin.cons_succ, Fin.snoc_castSucc]
    rfl
  · have h' : gap < e.succ := Fin.le_castSucc_iff.mp (le_of_not_gt h)
    rw [Fin.succAbove_of_lt_succ _ _ h']
    simp only [directedMarkFactor, dite_eq_right (not_lt_of_ge h'.le), dite_eq_left h',
      Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.pred_succ]

/-- Fold a product of marked vertex weights into a product of edge weights, preserving
the pointwise cap on the deleted edge and the intended row/column assignments off it. -/
theorem prod_kernel_mul_directedMarkFactor {α : Type*} {n : ℕ} (gap : Fin (n + 1))
    (K : Fin (n + 1) → α → α → ℝ) (W : Fin n → α → ℝ) (i j : α) (z : Fin n → α) :
    (let vertices : Fin (n + 2) → α := Fin.cons i (Fin.snoc (α := fun _ ↦ α) z j)
      ∏ e : Fin (n + 1), K e (vertices e.castSucc) (vertices e.succ) *
        directedMarkFactor gap W e (vertices e.castSucc) (vertices e.succ)) =
      (let vertices : Fin (n + 2) → α := Fin.cons i (Fin.snoc (α := fun _ ↦ α) z j)
        ∏ e : Fin (n + 1), K e (vertices e.castSucc) (vertices e.succ)) *
        ∏ e : Fin n, W e (z e) := by
  simp only [Finset.prod_mul_distrib]
  exact congrArg _ (prod_directedMarkFactor_eq gap W i j z)

/-- The marked chain weight with fixed endpoints and one factor per interior mark. -/
@[expose] noncomputable def markedKernelChain {α : Type*} {n : ℕ}
    (K : Fin (n + 1) → α → α → ℝ) (W : Fin n → α → ℝ) (x y : α) (z : Fin n → α) : ℝ :=
  let vertices : Fin (n + 2) → α := Fin.cons x (Fin.snoc (α := fun _ ↦ α) z y)
  (∏ e, K e (vertices e.castSucc) (vertices e.succ)) * ∏ i, W i (z i)

private theorem directedMarkFactor_succAbove_lt {α : Type*} {n : ℕ}
    (e : Fin (n + 1)) (W : Fin n → α → ℝ) (i : Fin n) (h : e.succAbove i < e) (x y : α) :
    directedMarkFactor e W (e.succAbove i) x y = W i y := by
  have hi : i.castSucc < e := by
    by_contra! hle
    have hs : e < i.succ := Fin.le_castSucc_iff.mp hle
    rw [Fin.succAbove_of_lt_succ _ _ hs] at h
    exact hs.not_gt h
  rw [Fin.succAbove_of_castSucc_lt _ _ hi]
  simp only [directedMarkFactor, dite_eq_left hi]
  rfl

private theorem directedMarkFactor_lt_succAbove {α : Type*} {n : ℕ}
    (e : Fin (n + 1)) (W : Fin n → α → ℝ) (i : Fin n) (h : e < e.succAbove i) (x y : α) :
    directedMarkFactor e W (e.succAbove i) x y = W i x := by
  have hi : e < i.succ := by
    by_contra! hle
    have hs : i.castSucc < e := Fin.castSucc_lt_iff_succ_le.mpr hle
    rw [Fin.succAbove_of_castSucc_lt _ _ hs] at h
    exact hs.not_gt h
  rw [Fin.succAbove_of_lt_succ _ _ hi]
  simp only [directedMarkFactor, dite_eq_right (not_lt_of_ge hi.le), dite_eq_left hi, Fin.pred_succ]

/-- Bound a sum of weighted chains by choosing one longest edge. Every retained edge is
discounted at rate `a`, and its row or column sum absorbs the mark it carries. The outer
factor recovers the discount at the fixed total duration. -/
theorem sum_markedKernelChains_fixedLength_le {α : Type*} (S : Finset α) {n M ℓ : ℕ}
    (D : Finset (Fin (n + 1) → Fin (M + 1))) (K : Fin (M + 1) → α → α → ℝ)
    (W : Fin n → α → ℝ) (w : Fin n → Fin (M + 1) → ℝ) {C a : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hD : ∀ d ∈ D, (∑ e, (d e : ℕ)) = ℓ)
    (hK : ∀ v x y, 0 ≤ K v x y) (hW : ∀ i x, 0 ≤ W i x) (hw : ∀ i v, 0 ≤ w i v)
    (hrow : ∀ i v x, (∑ y : ↥S, K v x y * W i y) ≤ w i v)
    (hcol : ∀ i v y, (∑ x : ↥S, K v x y * W i x) ≤ w i v)
    (hgap : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ j, d j ≤ d e) → ∀ x y, K (d e) x y ≤ C)
    (x y : α) :
    (∑ d ∈ D, ∑ z : Fin n → ↥S, markedKernelChain (fun e ↦ K (d e)) W x y (fun i ↦ z i)) ≤
      Real.exp (a * ℓ) * ((n + 1 : ℝ) * C *
        ∏ i : Fin n, ∑ v : Fin (M + 1), Real.exp (-(a * (v : ℕ))) * w i v) := by
  let F (d : Fin (n + 1) → Fin (M + 1)) (e j : Fin (n + 1)) (u v : α) :=
    (Real.exp (-(a * (d j : ℕ))) * K (d j) u v) * directedMarkFactor e W j u v
  let mass (d : Fin (n + 1) → Fin (M + 1)) :=
    ∑ z : Fin n → ↥S, markedKernelChain (fun e u v ↦ Real.exp (-(a * (d e : ℕ))) * K (d e) u v)
      W x y (fun i ↦ z i)
  have hcap : (∑ d ∈ D, mass d) ≤ (n + 1 : ℝ) * C *
      ∏ i : Fin n, ∑ v : Fin (M + 1), Real.exp (-(a * (v : ℕ))) * w i v := by
    refine sum_kernelChains_fixedLength_le S D F _ hC hD ?_ ?_ ?_ ?_ ?_ x y mass ?_ ?_
    · intro d hd e j u v
      refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (hK _ _ _)) ?_
      unfold directedMarkFactor
      split_ifs <;> first | exact hW _ _ | exact zero_le_one
    · intro i v
      exact mul_nonneg (Real.exp_nonneg _) (hw i v)
    · intro d hd e he i hi u
      simp only [F, directedMarkFactor_succAbove_lt e W i hi, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow i _ u) (Real.exp_nonneg _)
    · intro d hd e he i hi v
      simp only [F, directedMarkFactor_lt_succAbove e W i hi, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol i _ v) (Real.exp_nonneg _)
    · intro d hd e he u v
      simp only [F, directedMarkFactor_gap, mul_one]
      refine (mul_le_of_le_one_left (hK _ _ _) (Real.exp_le_one_iff.mpr ?_)).trans (hgap d hd e he u v)
      exact neg_nonpos.mpr (mul_nonneg ha (Nat.cast_nonneg _))
    · intro d hd
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg
        (Finset.prod_nonneg fun j _ ↦ mul_nonneg (Real.exp_nonneg _) (hK _ _ _))
        (Finset.prod_nonneg fun i _ ↦ hW _ _)
    · intro d hd e he
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro z _
      exact (prod_kernel_mul_directedMarkFactor e
        (fun j u v ↦ Real.exp (-(a * (d j : ℕ))) * K (d j) u v) W x y (fun i ↦ (z i : α))).symm
  calc
    _ = Real.exp (a * ℓ) * ∑ d ∈ D, mass d := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      unfold mass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have hsum : (∑ e, ((d e : ℕ) : ℝ)) = ℓ := by exact_mod_cast hD d hd
      have hexp : (∏ e, Real.exp (-(a * (d e : ℕ)))) = (Real.exp (a * ℓ))⁻¹ := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum, Real.exp_neg]
      simp only [markedKernelChain, Finset.prod_mul_distrib, hexp]
      field_simp [Real.exp_ne_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcap (Real.exp_nonneg _)

/-- A fixed-length marked chain bound whose retained gap caps may depend on the
deleted longest edge. This retains restrictions on any designated shorter gap. -/
theorem sum_markedKernelChains_fixedLength_le_with_caps {α : Type*} (S : Finset α) {n M ℓ : ℕ}
    (D : Finset (Fin (n + 1) → Fin (M + 1))) (K : Fin (M + 1) → α → α → ℝ)
    (W : Fin n → α → ℝ) (w : Fin (n + 1) → Fin n → Fin (M + 1) → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hD : ∀ d ∈ D, (∑ e, (d e : ℕ)) = ℓ)
    (hK : ∀ v x y, 0 ≤ K v x y) (hW : ∀ i x, 0 ≤ W i x) (hw : ∀ e i v, 0 ≤ w e i v)
    (hrow : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ j, d j ≤ d e) → ∀ i x,
      (∑ y : ↥S, K (d (e.succAbove i)) x y * W i y) ≤ w e i (d (e.succAbove i)))
    (hcol : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ j, d j ≤ d e) → ∀ i y,
      (∑ x : ↥S, K (d (e.succAbove i)) x y * W i x) ≤ w e i (d (e.succAbove i)))
    (hgap : ∀ d ∈ D, ∀ e : Fin (n + 1), (∀ j, d j ≤ d e) → ∀ x y, K (d e) x y ≤ C)
    (x y : α) :
    (∑ d ∈ D, ∑ z : Fin n → ↥S, markedKernelChain (fun e ↦ K (d e)) W x y (fun i ↦ z i)) ≤
      ∑ e : Fin (n + 1), C * ∏ i : Fin n, ∑ v, w e i v := by
  let F (d : Fin (n + 1) → Fin (M + 1)) (e j : Fin (n + 1)) (u v : α) :=
    K (d j) u v * directedMarkFactor e W j u v
  refine sum_kernelChains_fixedLength_le_with_caps S D F w hC hD ?_ hw ?_ ?_ ?_ x y _ ?_ ?_
  · intro d hd e j u v
    refine mul_nonneg (hK _ _ _) ?_
    unfold directedMarkFactor
    split_ifs <;> first | exact hW _ _ | exact zero_le_one
  · intro d hd e he i hi u
    simpa only [F, directedMarkFactor_succAbove_lt e W i hi] using hrow d hd e he i u
  · intro d hd e he i hi v
    simpa only [F, directedMarkFactor_lt_succAbove e W i hi] using hcol d hd e he i v
  · intro d hd e he u v
    simpa only [F, directedMarkFactor_gap, mul_one] using hgap d hd e he u v
  · intro d hd
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (Finset.prod_nonneg fun j _ ↦ hK _ _ _)
      (Finset.prod_nonneg fun i _ ↦ hW _ _)
  · intro d hd e he
    exact le_of_eq (Finset.sum_congr rfl fun z _ ↦
      (prod_kernel_mul_directedMarkFactor e (fun j ↦ K (d j)) W x y (fun i ↦ (z i : α))).symm)

end HalfSpaceKPZ.Polymer
