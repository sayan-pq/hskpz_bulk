module

public import HalfSpaceKPZ.Polymer.GeometricRSKFlagMinors
public import HalfSpaceKPZ.Polymer.StripPathDeterminant
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! # Boundary flag minors of positive strip transfer matrices -/

public section

open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The starting column of a path in the flag minor. -/
@[expose] def stripFlagStart {n k j : ℕ} (h : k ≤ j ∧ j ≤ n) (i : Fin k) : Fin n :=
  Fin.castLE (h.1.trans h.2) i

/-- The ending column of a path in the flag minor. -/
@[expose] def stripFlagFinish {n k j : ℕ} (h : k ≤ j ∧ j ≤ n) (i : Fin k) : Fin n :=
  ⟨j - k + i.val, by omega⟩

/-- The endpoints prescribed by the flag minor. -/
@[expose] def stripFlagEndpoints {n k j m : ℕ} (h : k ≤ j ∧ j ≤ n)
    (P : Fin k → StripPath n m) : Prop :=
  ∀ i, P i 0 = stripFlagStart h i ∧ P i (Fin.last m) = stripFlagFinish h i

instance {n k j m : ℕ} (h : k ≤ j ∧ j ≤ n) (P : Fin k → StripPath n m) :
    Decidable (stripFlagEndpoints h P) := by
  unfold stripFlagEndpoints
  infer_instance

/-- A strip flag minor is the sum of the weights of disjoint strip paths with
its prescribed endpoints. -/
theorem stripFlagMinor_eq_sum_disjoint {n k j : ℕ} (rows : List (Fin n → ℝ))
    (h : k ≤ j ∧ j ≤ n) :
    stripFlagMinor rows k j =
      ∑ P ∈ (Finset.univ : Finset (Fin k → StripPath n rows.length)).filter stripPathFamilyDisjoint,
        if stripFlagEndpoints h P then ∏ i, stripPathWeight rows (P i) else 0 := by
  classical
  rw [stripFlagMinor, dite_eq_left h]
  apply det_stripTransfer_eq_disjoint_path_families
  · exact fun _ _ hab ↦ hab
  · intro a b hab
    change j - k + a.val < j - k + b.val
    exact Nat.add_lt_add_left hab _

private theorem stripPathWeight_nonneg_of_pos {n : ℕ} {rows : List (Fin n → ℝ)}
    (hw : ∀ r : Fin rows.length, ∀ c, 0 < rows[r] c) (P : StripPath n rows.length) :
    0 ≤ stripPathWeight rows P := by
  rw [stripPathWeight]
  refine Finset.prod_nonneg fun r _ ↦ ?_
  rw [stripRowTransfer]
  split
  · exact Finset.prod_nonneg fun c _ ↦ (hw r c).le
  · exact le_rfl

private theorem stripPathWeight_pos_of_forward {n : ℕ} {rows : List (Fin n → ℝ)}
    (hw : ∀ r : Fin rows.length, ∀ c, 0 < rows[r] c) {P : StripPath n rows.length}
    (hP : ∀ r : Fin rows.length, P r.castSucc ≤ P r.succ) :
    0 < stripPathWeight rows P := by
  rw [stripPathWeight]
  refine Finset.prod_pos fun r _ ↦ ?_
  rw [stripRowTransfer, ite_eq_left (hP r)]
  exact Finset.prod_pos fun c _ ↦ hw r c

private theorem stripPath_forward_of_weight_ne_zero {n : ℕ} {rows : List (Fin n → ℝ)}
    {P : StripPath n rows.length} (hP : stripPathWeight rows P ≠ 0) :
    ∀ r : Fin rows.length, P r.castSucc ≤ P r.succ := by
  intro r
  by_contra hn
  apply hP
  rw [stripPathWeight]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hn)

private def stripFlagWitness {n k j m : ℕ} (h : k ≤ j ∧ j ≤ n) (i : Fin k) (r : Fin (m + 1)) : Fin n :=
  if r.val < k - i.val then stripFlagStart h i else stripFlagFinish h i

private theorem stripFlagWitness_endpoints {n k j m : ℕ} (h : k ≤ j ∧ j ≤ n) (hkm : k ≤ m) :
    stripFlagEndpoints h (stripFlagWitness (m := m) h) := by
  intro i
  refine ⟨ite_eq_left (by change 0 < k - i.val; omega), ?_⟩
  exact ite_eq_right (by change ¬ m < k - i.val; omega)

private theorem stripFlagWitness_forward {n k j m : ℕ} (h : k ≤ j ∧ j ≤ n) (i : Fin k)
    (r : Fin m) : stripFlagWitness h i r.castSucc ≤ stripFlagWitness h i r.succ := by
  unfold stripFlagWitness
  split_ifs <;> simp only [stripFlagStart, stripFlagFinish, Fin.le_iff_val_le_val, Fin.val_castLE]
  all_goals
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega

private theorem stripFlagWitness_disjoint {n k j m : ℕ} (h : k ≤ j ∧ j ≤ n) :
    stripPathFamilyDisjoint (stripFlagWitness (m := m) h) := by
  have hord (i l : Fin k) (hil : i < l) (r : Fin m) :
      stripFlagWitness h i r.succ < stripFlagWitness h l r.castSucc := by
    unfold stripFlagWitness
    split_ifs <;> simp only [stripFlagStart, stripFlagFinish, Fin.lt_def, Fin.val_castLE]
    all_goals
      change i.val < l.val at hil
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  intro i l hil r
  rcases lt_or_gt_of_ne hil with hlt | hgt
  · exact Finset.disjoint_left.mpr fun c hi hl ↦
      (hord i l hlt r).not_ge ((Finset.mem_Icc.mp hl).1.trans (Finset.mem_Icc.mp hi).2)
  · exact (Finset.disjoint_left.mpr fun c hl hi ↦
      (hord l i hgt r).not_ge ((Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hl).2)).symm

/-- Every feasible flag order has a disjoint family of positive weight. -/
theorem stripFlagMinor_pos {n k j : ℕ} (rows : List (Fin n → ℝ))
    (hw : ∀ r : Fin rows.length, ∀ c, 0 < rows[r] c)
    (hkm : k ≤ rows.length) (hkj : k ≤ j) (hjn : j ≤ n) :
    0 < stripFlagMinor rows k j := by
  classical
  let h := And.intro hkj hjn
  rw [stripFlagMinor_eq_sum_disjoint rows h]
  refine Finset.sum_pos' (fun P _ ↦ ?_) ⟨stripFlagWitness h, ?_, ?_⟩
  · split
    · exact Finset.prod_nonneg fun i _ ↦ stripPathWeight_nonneg_of_pos hw (P i)
    · exact le_rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, stripFlagWitness_disjoint h⟩
  · rw [ite_eq_left (stripFlagWitness_endpoints h hkm)]
    exact Finset.prod_pos fun i _ ↦ stripPathWeight_pos_of_forward hw (stripFlagWitness_forward h i)

private def stripFlagPrefixCols {n j : ℕ} (hjn : j ≤ n) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb hjn)

private theorem mem_stripFlagPrefixCols {n j : ℕ} (hjn : j ≤ n) (a : Fin n) :
    a ∈ stripFlagPrefixCols hjn ↔ a.val < j := by
  rw [stripFlagPrefixCols, Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact i.isLt
  · intro ha
    exact ⟨⟨a.val, ha⟩, Finset.mem_univ _, rfl⟩

private theorem card_stripFlagPrefixCols {n j : ℕ} (hjn : j ≤ n) :
    (stripFlagPrefixCols hjn).card = j := by
  simp only [stripFlagPrefixCols, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def stripFlagRow {n k m : ℕ} (P : Fin k → StripPath n m) (r : Fin m) : Finset (Fin n) :=
  Finset.univ.biUnion (fun i ↦ Finset.Icc (P i r.castSucc) (P i r.succ))

private theorem card_stripFlagRow {n k m : ℕ} {P : Fin k → StripPath n m}
    (hd : stripPathFamilyDisjoint P) (r : Fin m) :
    (stripFlagRow P r).card = ∑ i, (Finset.Icc (P i r.castSucc) (P i r.succ)).card := by
  rw [stripFlagRow, Finset.card_biUnion]
  exact fun i _ j _ hij ↦ hd i j hij r

private theorem stripFlagRow_subset {n k j m : ℕ} {P : Fin k → StripPath n m}
    {h : k ≤ j ∧ j ≤ n} (he : stripFlagEndpoints h P)
    (hf : ∀ i (r : Fin m), P i r.castSucc ≤ P i r.succ) (r : Fin m) :
    stripFlagRow P r ⊆ stripFlagPrefixCols h.2 := by
  intro a ha
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
  have hm : Monotone (P i) := Fin.monotone_iff_le_succ.mpr (hf i)
  have hal := (Finset.mem_Icc.mp hi).2.trans (hm (Fin.le_last _))
  rw [(he i).2] at hal
  apply (mem_stripFlagPrefixCols h.2 a).2
  have hal' : a.val ≤ j - k + i.val := hal
  have hi' := i.isLt
  omega

private theorem sum_succ_sub_castSucc {m : ℕ} (u : Fin (m + 1) → ℤ) :
    (∑ r : Fin m, (u r.succ - u r.castSucc)) = u (Fin.last m) - u 0 := by
  induction m with
  | zero => simp [Fin.last_zero]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    change u 1 - u 0 + (∑ r : Fin m, (u r.succ.succ - u r.castSucc.succ)) = _
    have ht := ih (u ∘ Fin.succ)
    simp only [Function.comp_def, Fin.succ_last, Fin.succ_zero_eq_one] at ht
    rw [ht]
    simp only [Nat.succ_eq_add_one]
    omega

private theorem sum_stripPath_interval_card {n m : ℕ} {Q : StripPath n m}
    (hQ : ∀ r : Fin m, Q r.castSucc ≤ Q r.succ) :
    ((∑ r : Fin m, (Finset.Icc (Q r.castSucc) (Q r.succ)).card : ℕ) : ℤ) =
      ((Q (Fin.last m)).val : ℤ) - (Q 0).val + m := by
  rw [Nat.cast_sum]
  have hterm (r : Fin m) : ((Finset.Icc (Q r.castSucc) (Q r.succ)).card : ℤ) =
      ((Q r.succ).val : ℤ) - (Q r.castSucc).val + 1 := by
    have h : (Q r.castSucc).val ≤ (Q r.succ).val := hQ r
    rw [Fin.card_Icc, Int.ofNat_sub (h.trans (Nat.le_succ _))]
    push_cast
    omega
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_succ_sub_castSucc (fun r ↦ ((Q r).val : ℤ))]
  simp

private theorem sum_stripFlag_interval_card {n k j m : ℕ} {P : Fin k → StripPath n m}
    {h : k ≤ j ∧ j ≤ n} (he : stripFlagEndpoints h P)
    (hf : ∀ i (r : Fin m), P i r.castSucc ≤ P i r.succ) (i : Fin k) :
    (∑ r : Fin m, (Finset.Icc (P i r.castSucc) (P i r.succ)).card) = j - k + m := by
  have hi := sum_stripPath_interval_card (hf i)
  rw [(he i).1, (he i).2] at hi
  change _ = ((j - k + i.val : ℕ) : ℤ) - (i.val : ℤ) + m at hi
  have hint : ((∑ r : Fin m, (Finset.Icc (P i r.castSucc) (P i r.succ)).card : ℕ) : ℤ) =
      ((j - k + m : ℕ) : ℤ) := by
    rw [hi, Nat.cast_add, Nat.cast_add]
    omega
  exact_mod_cast hint

private theorem sum_stripFlagRow_card {n k j m : ℕ} {P : Fin k → StripPath n m}
    {h : k ≤ j ∧ j ≤ n} (he : stripFlagEndpoints h P)
    (hf : ∀ i (r : Fin m), P i r.castSucc ≤ P i r.succ) (hd : stripPathFamilyDisjoint P) :
    (∑ r : Fin m, (stripFlagRow P r).card) = k * (j - k + m) := by
  simp_rw [card_stripFlagRow hd]
  rw [Finset.sum_comm]
  simp only [sum_stripFlag_interval_card he hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id]

/-- An order strictly between the strip height and the prefix width cannot fit
all its prescribed disjoint paths inside the prefix. -/
theorem stripFlagMinor_eq_zero_of_height_lt {n k j : ℕ} (rows : List (Fin n → ℝ))
    (hmk : rows.length < k) (hkj : k < j) (hjn : j ≤ n) :
    stripFlagMinor rows k j = 0 := by
  classical
  let h := And.intro hkj.le hjn
  rw [stripFlagMinor_eq_sum_disjoint rows h]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  split_ifs with he <;> try rfl
  by_contra hn
  have hf (i : Fin k) : ∀ r : Fin rows.length, P i r.castSucc ≤ P i r.succ :=
    stripPath_forward_of_weight_ne_zero (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _))
  have hd := (Finset.mem_filter.mp hP).2
  have hcap : ∑ r : Fin rows.length, (stripFlagRow P r).card ≤ rows.length * j := by
    calc
      _ ≤ ∑ _ : Fin rows.length, j := Finset.sum_le_sum fun r _ ↦
        (Finset.card_le_card (stripFlagRow_subset he hf r)).trans_eq (card_stripFlagPrefixCols hjn)
      _ = _ := by simp
  rw [sum_stripFlagRow_card he hf hd] at hcap
  have hlt := Nat.mul_lt_mul_of_pos_right hmk (by omega : 0 < j - k)
  have hsplit : k + (j - k) = j := by omega
  have hj : rows.length * j = rows.length * k + rows.length * (j - k) := by
    rw [← Nat.mul_add, hsplit]
  rw [hj, Nat.mul_add, Nat.mul_comm k rows.length] at hcap
  omega

private theorem stripFlagRow_eq_prefixCols_of_card_capacity {n k j m : ℕ}
    {P : Fin k → StripPath n m} {h : k ≤ j ∧ j ≤ n} (he : stripFlagEndpoints h P)
    (hf : ∀ i (r : Fin m), P i r.castSucc ≤ P i r.succ) (hd : stripPathFamilyDisjoint P)
    (hfull : k * (j - k + m) = m * j) (r : Fin m) : stripFlagRow P r = stripFlagPrefixCols h.2 := by
  have hcap (r' : Fin m) : (stripFlagRow P r').card ≤ j :=
    (Finset.card_le_card (stripFlagRow_subset he hf r')).trans_eq (card_stripFlagPrefixCols h.2)
  have heq : (stripFlagRow P r).card = j := by
    by_contra hn
    have hlt := lt_of_le_of_ne (hcap r) hn
    have hsum : (∑ r' : Fin m, (stripFlagRow P r').card) < ∑ _ : Fin m, j :=
      Finset.sum_lt_sum (fun x _ ↦ hcap x) ⟨r, Finset.mem_univ _, hlt⟩
    simp only [sum_stripFlagRow_card he hf hd, hfull, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, lt_irrefl] at hsum
  exact Finset.eq_of_subset_of_card_le (stripFlagRow_subset he hf r)
    ((card_stripFlagPrefixCols h.2).trans heq.symm).le

private theorem stripFlag_intervals_ordered {n k m : ℕ} {P : Fin k → StripPath n m}
    (hf : ∀ i (r : Fin m), P i r.castSucc ≤ P i r.succ) (hd : stripPathFamilyDisjoint P)
    (hstart : StrictMono (fun i ↦ P i 0)) (r : Fin m) {i l : Fin k} (hil : i < l) :
    P i r.succ < P l r.castSucc := by
  have hstep (s : Fin m) (hs : StrictMono (fun i ↦ P i s.castSucc)) {i l : Fin k} (hil : i < l) :
      P i s.succ < P l s.castSucc := by
    by_contra! h
    exact (Finset.disjoint_left.mp (hd i l hil.ne s))
      (Finset.mem_Icc.mpr ⟨(hs hil).le, h⟩) (Finset.mem_Icc.mpr ⟨le_rfl, hf l s⟩)
  have hmono (s : Fin (m + 1)) : StrictMono (fun i ↦ P i s) := by
    induction s using Fin.induction with
    | zero => exact hstart
    | succ s ih =>
      intro a b hab
      exact (hstep s ih hab).trans_le (hf b s)
  exact hstep r (hmono r.castSucc) hil

private theorem stripFlag_exit_eq_of_full_row {n k j m : ℕ} {P : Fin k → StripPath n m}
    {h : k ≤ j ∧ j ≤ n} (hf : ∀ i (r : Fin m), P i r.castSucc ≤ P i r.succ)
    (hd : stripPathFamilyDisjoint P) (hstart : StrictMono (fun i ↦ P i 0)) (r : Fin m)
    (hcover : stripFlagRow P r = stripFlagPrefixCols h.2) (i : Fin k) :
    (P i r.succ).val =
      if hi : i.val + 1 < k then (P ⟨i.val + 1, hi⟩ r.castSucc).val - 1 else j - 1 := by
  have hord {a b : Fin k} (hab : a < b) : P a r.succ < P b r.castSucc :=
    stripFlag_intervals_ordered hf hd hstart r hab
  have hm₀ : Monotone (fun l ↦ P l r.castSucc) :=
    (show StrictMono (fun l ↦ P l r.castSucc) from
      fun a b hab ↦ lt_of_le_of_lt (hf a r) (hord hab)).monotone
  have hm₁ : Monotone (fun l ↦ P l r.succ) :=
    (show StrictMono (fun l ↦ P l r.succ) from
      fun a b hab ↦ (hord hab).trans_le (hf b r)).monotone
  have hend : (P i r.succ).val < j := by
    apply (mem_stripFlagPrefixCols h.2 _).mp
    rw [← hcover]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hf i r, le_rfl⟩⟩
  split_ifs with hi
  · let i' : Fin k := ⟨i.val + 1, hi⟩
    have hii' : i < i' := Nat.lt_succ_self _
    have hlt : (P i r.succ).val < (P i' r.castSucc).val := hord hii'
    change (P i r.succ).val = (P i' r.castSucc).val - 1
    by_contra hgap
    let a : Fin n := ⟨(P i r.succ).val + 1, by have hx := (P i' r.castSucc).isLt; omega⟩
    have hai : P i r.succ < a := Nat.lt_succ_self _
    have hai' : a < P i' r.castSucc := by change (P i r.succ).val + 1 < (P i' r.castSucc).val; omega
    have ha : a ∈ stripFlagRow P r := by
      rw [hcover, mem_stripFlagPrefixCols]
      change (P i r.succ).val + 1 < j
      have hprefix : (P i' r.castSucc).val < j := by
        apply (mem_stripFlagPrefixCols h.2 _).mp
        rw [← hcover]
        exact Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, hf i' r⟩⟩
      exact Nat.lt_of_lt_of_le (show a.val < (P i' r.castSucc).val from hai') hprefix.le
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp ha
    rcases le_or_gt l i with hli | hli
    · exact hai.not_ge ((Finset.mem_Icc.mp hl).2.trans (hm₁ hli))
    · have hli' : i' ≤ l := hli
      exact hai'.not_ge ((hm₀ hli').trans (Finset.mem_Icc.mp hl).1)
  · let a : Fin n := ⟨j - 1, by have hi' := i.isLt; omega⟩
    have ha : a ∈ stripFlagRow P r := by
      rw [hcover, mem_stripFlagPrefixCols]
      change j - 1 < j
      have hi' := i.isLt
      omega
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp ha
    have hli : l ≤ i := by
      change l.val ≤ i.val
      have hl' := l.isLt
      omega
    have hal : a ≤ P i r.succ := (Finset.mem_Icc.mp hl).2.trans (hm₁ hli)
    change j - 1 ≤ (P i r.succ).val at hal
    omega

private theorem stripFlag_eq_of_complete {n k j m : ℕ} {P Q : Fin k → StripPath n m}
    {h : k ≤ j ∧ j ≤ n} (hP₀ : stripFlagEndpoints h P) (hQ₀ : stripFlagEndpoints h Q)
    (hfP : ∀ i (r : Fin m), P i r.castSucc ≤ P i r.succ)
    (hfQ : ∀ i (r : Fin m), Q i r.castSucc ≤ Q i r.succ)
    (hdP : stripPathFamilyDisjoint P) (hdQ : stripPathFamilyDisjoint Q)
    (hfull : k * (j - k + m) = m * j) : P = Q := by
  have hstart {S : Fin k → StripPath n m} (hS : stripFlagEndpoints h S) :
      StrictMono (fun i ↦ S i 0) := by
    intro i l hil
    change S i 0 < S l 0
    rw [(hS i).1, (hS l).1]
    exact hil
  have heq (r : Fin (m + 1)) : ∀ i, P i r = Q i r := by
    induction r using Fin.induction with
    | zero => exact fun i ↦ (hP₀ i).1.trans (hQ₀ i).1.symm
    | succ r ih =>
      intro i
      apply Fin.ext
      rw [stripFlag_exit_eq_of_full_row (h := h) hfP hdP (hstart hP₀) r
          (stripFlagRow_eq_prefixCols_of_card_capacity hP₀ hfP hdP hfull r),
        stripFlag_exit_eq_of_full_row (h := h) hfQ hdQ (hstart hQ₀) r
          (stripFlagRow_eq_prefixCols_of_card_capacity hQ₀ hfQ hdQ hfull r)]
      split_ifs
      · rw [ih]
      · rfl
  exact funext fun i ↦ funext fun r ↦ heq r i

private theorem prod_stripFlagWeight_eq_of_complete {n k j : ℕ} {rows : List (Fin n → ℝ)}
    {P : Fin k → StripPath n rows.length} {h : k ≤ j ∧ j ≤ n} (he : stripFlagEndpoints h P)
    (hf : ∀ i (r : Fin rows.length), P i r.castSucc ≤ P i r.succ) (hd : stripPathFamilyDisjoint P)
    (hfull : k * (j - k + rows.length) = rows.length * j) :
    (∏ i, stripPathWeight rows (P i)) =
      ∏ r : Fin rows.length, ∏ c : Fin j, rows[r] (Fin.castLE h.2 c) := by
  simp_rw [stripPathWeight, stripRowTransfer, ite_eq_left (hf _ _)]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro r _
  rw [← Finset.prod_biUnion (fun i _ l _ hil ↦ hd i l hil r),
    show Finset.univ.biUnion (fun i ↦ Finset.Icc (P i r.castSucc) (P i r.succ)) =
        stripFlagPrefixCols h.2 from stripFlagRow_eq_prefixCols_of_card_capacity he hf hd hfull r,
    stripFlagPrefixCols, Finset.prod_map]
  rfl

private theorem stripFlagMinor_eq_prod_of_complete {n k j : ℕ} (rows : List (Fin n → ℝ))
    {h : k ≤ j ∧ j ≤ n} {P : Fin k → StripPath n rows.length} (hP₀ : stripFlagEndpoints h P)
    (hfP : ∀ i (r : Fin rows.length), P i r.castSucc ≤ P i r.succ) (hdP : stripPathFamilyDisjoint P)
    (hfull : k * (j - k + rows.length) = rows.length * j) :
    stripFlagMinor rows k j = ∏ r : Fin rows.length, ∏ c : Fin j, rows[r] (Fin.castLE h.2 c) := by
  classical
  rw [stripFlagMinor_eq_sum_disjoint rows h]
  rw [Finset.sum_eq_single_of_mem P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdP⟩)]
  · rw [ite_eq_left hP₀]
    exact prod_stripFlagWeight_eq_of_complete hP₀ hfP hdP hfull
  · intro Q hQ hne
    split_ifs with hQ₀ <;> try rfl
    by_contra hn
    have hfQ (i : Fin k) : ∀ r : Fin rows.length, Q i r.castSucc ≤ Q i r.succ :=
      stripPath_forward_of_weight_ne_zero (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _))
    exact hne (stripFlag_eq_of_complete hQ₀ hP₀ hfQ hfP (Finset.mem_filter.mp hQ).2 hdP hfull)

/-- At order equal to the height, every vertex in the prefix is occupied, and
the unique contributing family has weight equal to the product of the prefix. -/
theorem stripFlagMinor_eq_prod_of_height {n j : ℕ} (rows : List (Fin n → ℝ))
    (hmj : rows.length ≤ j) (hjn : j ≤ n) :
    stripFlagMinor rows rows.length j =
      ∏ r : Fin rows.length, ∏ c : Fin j, rows[r] (Fin.castLE hjn c) := by
  let h := And.intro hmj hjn
  exact stripFlagMinor_eq_prod_of_complete rows (stripFlagWitness_endpoints h le_rfl)
    (stripFlagWitness_forward h) (stripFlagWitness_disjoint h) (by rw [Nat.sub_add_cancel hmj])

/-- Occupying all columns of a prefix yields its full product, even when the
prefix width exceeds the height. -/
theorem stripFlagMinor_eq_prod_of_width {n j : ℕ} (rows : List (Fin n → ℝ)) (hjn : j ≤ n) :
    stripFlagMinor rows j j = ∏ r : Fin rows.length, ∏ c : Fin j, rows[r] (Fin.castLE hjn c) := by
  let h := And.intro (le_refl j) hjn
  let P (i : Fin j) (_ : Fin (rows.length + 1)) := stripFlagStart h i
  have hP₀ : stripFlagEndpoints h P := by
    intro i
    refine ⟨rfl, Fin.ext ?_⟩
    change i.val = j - j + i.val
    simp
  have hdP : stripPathFamilyDisjoint P := by
    intro i l hil r
    change Disjoint (Finset.Icc (stripFlagStart h i) (stripFlagStart h i))
      (Finset.Icc (stripFlagStart h l) (stripFlagStart h l))
    rw [Finset.Icc_self, Finset.Icc_self, Finset.disjoint_singleton]
    exact fun heq ↦ hil (Fin.ext (congrArg (fun q : Fin n ↦ q.val) heq))
  exact stripFlagMinor_eq_prod_of_complete rows hP₀ (fun _ _ ↦ le_rfl) hdP
    (by rw [Nat.sub_self, zero_add, Nat.mul_comm])

end HalfSpaceKPZ.Polymer
