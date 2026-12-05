module

public import HalfSpaceKPZ.Polymer.Lattice
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Folding the symmetric log-gamma partition at the diagonal -/

public section

namespace HalfSpaceKPZ.Polymer

private theorem time_swap (p : Site) : time p.swap = time p := by simp [time, add_comm]

private theorem step_swap (p : Site) (b : Bool) : step p.swap (!b) = (step p b).swap := by
  cases b <;> rfl

private theorem endpoint_swap_map_not (p : Site) (xs : List Bool) :
    endpoint p.swap (xs.map (! ·)) = (endpoint p xs).swap := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih =>
    simp only [endpoint, List.map_cons, List.foldl_cons]
    rw [step_swap]
    exact ih (step p b)

private theorem pathWeight_swap_map_not {R : Type*} [Monoid R] (w : Site → R)
    (hw : ∀ p, w p.swap = w p) (p : Site) (xs : List Bool) :
    pathWeight w p.swap (xs.map (! ·)) = pathWeight w p xs := by
  induction xs generalizing p with
  | nil => simp [hw]
  | cons b xs ih => simp [pathWeight_cons, hw, step_swap, ih]

/-- Reflecting both endpoints preserves the partition for a symmetric environment. -/
theorem partition_swap {R : Type*} [CommSemiring R] (w : Site → R) (hw : ∀ p, w p.swap = w p)
    (p q : Site) : partition w p.swap q.swap = partition w p q := by
  have hlen : stepCount p.swap q.swap = stepCount p q := by simp [stepCount, time_swap]
  rw [partition, partition, hlen]
  let e : (Fin (stepCount p q) → Bool) ≃ (Fin (stepCount p q) → Bool) :=
    Equiv.piCongrRight (fun _ ↦ (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool))
  refine (Fintype.sum_equiv e _ _ fun word ↦ ?_).symm
  have hw' : List.ofFn (e word) = (List.ofFn word).map (! ·) := by
    rw [List.map_ofFn]
    rfl
  rw [hw', endpoint_swap_map_not, pathWeight_swap_map_not w hw]
  have heq : (endpoint p (List.ofFn word)).swap = q.swap ↔ endpoint p (List.ofFn word) = q :=
    ⟨fun h ↦ by simpa only [Prod.swap_swap] using congrArg Prod.swap h, congrArg Prod.swap⟩
  simp only [heq]

private theorem partition_eq_ite_of_stepCount_zero {R : Type*} [CommSemiring R]
    (w : Site → R) {p q : Site} (hz : stepCount p q = 0) :
    partition w p q = if p = q then w p else 0 := by
  let _ : Unique (Fin 0 → Bool) := ⟨⟨fun i ↦ i.elim0⟩, fun _ ↦ funext fun i ↦ i.elim0⟩
  rw [partition, hz, Fintype.sum_unique]
  simp [endpoint]

theorem stepCount_step_of_pos {p q : Site} (h : 0 < stepCount p q) (b : Bool) :
    stepCount (step p b) q + 1 = stepCount p q := by
  unfold stepCount at *
  rw [time_step]
  omega

/-- At positive duration the first vertex can be factored out before summing
over both possible first steps. -/
theorem partition_eq_first_step {R : Type*} [CommSemiring R] (w : Site → R)
    {p q : Site} (h : 0 < stepCount p q) :
    partition w p q = w p * (partition w (step p true) q + partition w (step p false) q) := by
  let n := stepCount (step p true) q
  have hlen : stepCount p q = n + 1 := (stepCount_step_of_pos h true).symm
  have hstep (b : Bool) : stepCount (step p b) q = n := by
    have hb := stepCount_step_of_pos h b
    omega
  rw [partition, hlen,
    ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, pathWeight_cons,
    show ∀ b bs, endpoint p (b :: bs) = endpoint (step p b) bs from fun _ _ ↦ rfl]
  have hterm (b : Bool) :
      (∑ word : Fin n → Bool, if endpoint (step p b) (List.ofFn word) = q then
        w p * pathWeight w (step p b) (List.ofFn word) else 0) = w p * partition w (step p b) q := by
    rw [partition, hstep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun word _ ↦ by split_ifs <;> simp
  rw [hterm true, hterm false, mul_add]

private theorem halfWeights_eq_zero_of_position_neg (bulk : Site → ℝ) (boundary : ℤ → ℝ)
    {p : Site} (h : position p < 0) : halfWeights bulk boundary p = 0 := by
  unfold position at h
  simp [halfWeights, show ¬ p.2 < p.1 by omega, show p.1 ≠ p.2 by omega]

private theorem weights_of_position_pos (bulk : Site → ℝ) (boundary : ℤ → ℝ)
    {p : Site} (h : 0 < position p) :
    halfWeights bulk boundary p = bulk p ∧ dirichletWeights bulk p = bulk p ∧
      symmetricWeights bulk boundary p = bulk p := by
  unfold position at h
  have hp : p.2 < p.1 := by omega
  exact ⟨by simp [halfWeights, hp], by simp [dirichletWeights, halfWeights, hp],
    by simp [symmetricWeights, hp]⟩

/-- The sum of the two reflected symmetric partitions gives the half-space
partition. Their difference gives the Dirichlet partition. These identities
include endpoints on the diagonal and both endpoint weights. -/
theorem partition_fold_sum_and_diff (bulk : Site → ℝ) (boundary : ℤ → ℝ)
    {p q : Site} (hp : 0 ≤ position p) (hq : 0 ≤ position q) :
    partition (halfWeights bulk boundary) p q =
      partition (symmetricWeights bulk boundary) p q + partition (symmetricWeights bulk boundary) p q.swap ∧
    partition (dirichletWeights bulk) p q =
      partition (symmetricWeights bulk boundary) p q - partition (symmetricWeights bulk boundary) p q.swap := by
  let H := halfWeights bulk boundary
  let D := dirichletWeights bulk
  let S := symmetricWeights bulk boundary
  have hswap (v : Site) : partition S v.swap q = partition S v q.swap := by
    have h := partition_swap S (symmetricWeights_swap bulk boundary) v q.swap
    rwa [Prod.swap_swap] at h
  have hswap' (v : Site) : partition S v.swap q.swap = partition S v q :=
    partition_swap S (symmetricWeights_swap bulk boundary) v q
  let result (v : Site) :=
    partition H v q = partition S v q + partition S v q.swap ∧
    partition D v q = partition S v q - partition S v q.swap
  change result p
  have hrec (n : ℕ) : ∀ v : Site, stepCount v q = n → 0 ≤ position v → result v := by
    induction n with
    | zero =>
      intro v hv hvpos
      have hs : stepCount v q.swap = 0 := by simpa [stepCount, time_swap] using hv
      unfold result
      rw [partition_eq_ite_of_stepCount_zero H hv, partition_eq_ite_of_stepCount_zero D hv,
        partition_eq_ite_of_stepCount_zero S hv, partition_eq_ite_of_stepCount_zero S hs]
      by_cases h : v = q
      · subst v
        by_cases hz : q = q.swap
        · have eq : q.1 = q.2 := congrArg Prod.fst hz
          rcases q with ⟨x, y⟩
          change x = y at eq
          subst y
          simp [H, D, S, dirichletWeights]
        · have hpos : 0 < position q := by
            unfold position at *
            have hne : q.1 ≠ q.2 := fun h ↦ hz (Prod.ext h h.symm)
            omega
          obtain ⟨hH, hD, hS⟩ := weights_of_position_pos bulk boundary hpos
          simp [hz, H, D, S, hH, hD, hS]
      · have hs' : v ≠ q.swap := by
          intro heq
          rw [heq] at hvpos
          have he : q.1 = q.2 := by unfold position at *; simp only [Prod.fst_swap, Prod.snd_swap] at hvpos; omega
          exact h (heq.trans (Prod.ext he.symm he))
        simp [h, hs']
    | succ n ih =>
      intro v hv hvpos
      have hn : 0 < stepCount v q := by omega
      have hstep (b : Bool) : stepCount (step v b) q = n := by
        have hs := stepCount_step_of_pos hn b
        omega
      have hq' : 0 < stepCount v q.swap := by simpa [stepCount, time_swap] using hn
      have hv₁ : 0 ≤ position (step v true) := by rw [position_step]; simp; omega
      obtain ⟨hH₁, hD₁⟩ := ih (step v true) (hstep true) hv₁
      by_cases hz : position v = 0
      · have heq : v.1 = v.2 := by unfold position at hz; omega
        have hvD : D v = 0 := dirichletWeights_eq_zero bulk (le_of_eq heq)
        have hvH : H v = boundary v.1 := by simp [H, halfWeights, heq]
        have hvS : S v = boundary v.1 / 2 := by simp [S, symmetricWeights, heq]
        have hvR : (step v true).swap = step v false := by
          apply Prod.ext <;> simp [step, heq]
        have hneg : position (step v false) < 0 := by rw [position_step, hz]; norm_num
        have hH₀ : partition H (step v false) q = 0 :=
          partition_eq_zero_of_start_weight (halfWeights_eq_zero_of_position_neg bulk boundary hneg)
        have hvSwap : v.swap = v := Prod.ext heq.symm heq
        have hS_eq : partition S v q.swap = partition S v q := by
          simpa only [hvSwap] using hswap' v
        unfold result
        constructor
        · rw [partition_eq_first_step H hn, partition_eq_first_step S hn, partition_eq_first_step S hq',
            hvH, hvS, hH₀, add_zero, hH₁, ← hvR, hswap, hswap']
          ring
        · rw [partition_eq_zero_of_start_weight hvD, hS_eq, sub_self]
      · have hpos : 0 < position v := lt_of_le_of_ne hvpos (Ne.symm hz)
        have hv₀ : 0 ≤ position (step v false) := by rw [position_step]; simp; omega
        obtain ⟨hH₀, hD₀⟩ := ih (step v false) (hstep false) hv₀
        obtain ⟨hvH, hvD, hvS⟩ := weights_of_position_pos bulk boundary hpos
        unfold result
        constructor
        · rw [partition_eq_first_step H hn, partition_eq_first_step S hn, partition_eq_first_step S hq',
            show H v = bulk v from hvH, show S v = bulk v from hvS, hH₀, hH₁]
          ring
        · rw [partition_eq_first_step D hn, partition_eq_first_step S hn, partition_eq_first_step S hq',
            show D v = bulk v from hvD, show S v = bulk v from hvS, hD₀, hD₁]
          ring
  exact hrec (stepCount p q) p rfl hp

/-- For a diagonal start the half-space partition is twice either symmetric
partition, as in (5.2). -/
theorem partition_half_eq_two_symmetric_of_diagonal (bulk : Site → ℝ) (boundary : ℤ → ℝ)
    (i : ℤ) {q : Site} (hq : 0 ≤ position q) :
    partition (halfWeights bulk boundary) (i, i) q =
      2 * partition (symmetricWeights bulk boundary) (i, i) q ∧
    partition (halfWeights bulk boundary) (i, i) q =
      2 * partition (symmetricWeights bulk boundary) (i, i) q.swap := by
  have h := (partition_fold_sum_and_diff bulk boundary (p := (i, i)) (by simp [position]) hq).1
  have he := partition_swap (symmetricWeights bulk boundary) (symmetricWeights_swap bulk boundary) (i, i) q
  change partition (symmetricWeights bulk boundary) (i, i) q.swap = _ at he
  rw [he] at h
  rw [he]
  simpa only [two_mul] using And.intro h h

/-- The touching contribution in (5.3) is twice the symmetric partition to the
transposed endpoint. The identity holds also at the diagonal start. -/
theorem partition_half_sub_dirichlet_eq_two_symmetric_swap (bulk : Site → ℝ) (boundary : ℤ → ℝ)
    {p q : Site} (hp : 0 ≤ position p) (hq : 0 ≤ position q) :
    partition (halfWeights bulk boundary) p q - partition (dirichletWeights bulk) p q =
      2 * partition (symmetricWeights bulk boundary) p q.swap := by
  obtain ⟨hH, hD⟩ := partition_fold_sum_and_diff bulk boundary hp hq
  rw [hH, hD]
  ring

/-- First-diagonal prefix weights with at most n steps. Stop on arrival and
assign weight one to the diagonal endpoint, omitting its environment weight. -/
@[expose] def firstDiagonalPrefix (bulk : Site → ℝ) (j : ℤ) : ℕ → Site → ℝ
  | 0, p => if p = (j, j) then 1 else 0
  | n + 1, p =>
    if p.1 = p.2 then
      if p = (j, j) then 1 else 0
    else bulk p * (firstDiagonalPrefix bulk j n (step p true) +
      firstDiagonalPrefix bulk j n (step p false))

/-- Words reaching the designated diagonal site before reaching any other
diagonal vertex, with the length bounded by the given horizon. -/
def firstDiagonalWords (j : ℤ) : ℕ → Site → Finset (List Bool)
  | 0, p => if p = (j, j) then {[]} else ∅
  | n + 1, p =>
    if p.1 = p.2 then
      if p = (j, j) then {[]} else ∅
    else
      ((firstDiagonalWords j n (step p true)).map ⟨List.cons true, fun _ _ h ↦ (List.cons.inj h).2⟩) ∪
        ((firstDiagonalWords j n (step p false)).map ⟨List.cons false, fun _ _ h ↦ (List.cons.inj h).2⟩)

private theorem dropLast_vertices_cons (p : Site) (b : Bool) (bs : List Bool) :
    (vertices p (b :: bs)).dropLast = p :: (vertices (step p b) bs).dropLast := by
  change (p :: vertices (step p b) bs).dropLast = _
  rw [List.dropLast_cons_of_ne_nil]
  exact fun h ↦ by simpa [h] using start_mem_vertices (step p b) bs

private theorem cons_mem_map_cons (a b : Bool) (S : Finset (List Bool)) (bs : List Bool) :
    b :: bs ∈ S.map ⟨List.cons a, fun _ _ h ↦ (List.cons.inj h).2⟩ ↔ a = b ∧ bs ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨v, hv, h⟩
    change a :: v = b :: bs at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨rfl, hv⟩
  · rintro ⟨rfl, h⟩
    exact ⟨bs, h, rfl⟩

theorem mem_firstDiagonalWords {j : ℤ} {n : ℕ} {p : Site} {word : List Bool} :
    word ∈ firstDiagonalWords j n p ↔
      word.length ≤ n ∧ endpoint p word = (j, j) ∧
      ∀ z ∈ (vertices p word).dropLast, z.1 ≠ z.2 := by
  induction n generalizing p word with
  | zero =>
    by_cases h : p = (j, j) <;> cases word <;> simp_all [firstDiagonalWords, endpoint, vertices]
  | succ n ih =>
    cases word with
    | nil =>
      by_cases h : p = (j, j)
      · simp [firstDiagonalWords, h, endpoint, vertices]
      · by_cases he : p.1 = p.2
        · simp [firstDiagonalWords, he, h, endpoint]
        · simp [firstDiagonalWords, he, h, endpoint, Finset.mem_map]
    | cons b bs =>
      rw [dropLast_vertices_cons]
      have he : endpoint p (b :: bs) = endpoint (step p b) bs := rfl
      simp only [he, List.length_cons, Nat.succ_le_succ_iff, List.mem_cons, forall_eq_or_imp]
      by_cases hp : p.1 = p.2
      · by_cases h : p = (j, j) <;> simp [firstDiagonalWords, hp, h]
      · simp only [firstDiagonalWords, ite_eq_right hp, Finset.mem_union, cons_mem_map_cons, ih]
        cases b <;> simp [hp]

theorem firstDiagonalPrefix_eq_sum_words (bulk : Site → ℝ) (j : ℤ) (n : ℕ) (p : Site) :
    firstDiagonalPrefix bulk j n p =
      ∑ word ∈ firstDiagonalWords j n p, ((vertices p word).dropLast.map bulk).prod := by
  induction n generalizing p with
  | zero =>
    by_cases h : p = (j, j) <;> simp [firstDiagonalPrefix, firstDiagonalWords, h, vertices]
  | succ n ih =>
    by_cases hp : p.1 = p.2
    · by_cases h : p = (j, j) <;> simp [firstDiagonalPrefix, firstDiagonalWords, hp, h, vertices]
    · simp only [firstDiagonalPrefix, firstDiagonalWords, ite_eq_right hp, ih]
      rw [Finset.sum_union (by
        apply Finset.disjoint_left.2
        intro word ht hf
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
        obtain ⟨v, _, heq⟩ := Finset.mem_map.mp hf
        cases heq)]
      rw [Finset.sum_map, Finset.sum_map]
      change bulk p *
          ((∑ word ∈ firstDiagonalWords j n (step p true), ((vertices (step p true) word).dropLast.map bulk).prod) +
           ∑ word ∈ firstDiagonalWords j n (step p false), ((vertices (step p false) word).dropLast.map bulk).prod) =
        (∑ word ∈ firstDiagonalWords j n (step p true), ((vertices p (true :: word)).dropLast.map bulk).prod) +
        ∑ word ∈ firstDiagonalWords j n (step p false), ((vertices p (false :: word)).dropLast.map bulk).prod
      simp only [dropLast_vertices_cons, List.map_cons, List.prod_cons, ← Finset.mul_sum, mul_add]

private theorem firstDiagonalPrefix_at_wall (bulk : Site → ℝ) (j i : ℤ) (n : ℕ) :
    firstDiagonalPrefix bulk j n (i, i) = if i = j then 1 else 0 := by
  cases n <;> simp [firstDiagonalPrefix]

/-- Decomposition by the first diagonal vertex, with the diagonal factor
included only in the suffix. The lower endpoint of the sum may start anywhere
at or below the first coordinate of p. -/
theorem partition_half_sub_dirichlet_eq_sum_firstDiagonalPrefix
    (bulk : Site → ℝ) (boundary : ℤ → ℝ) {p q : Site} (hp : 0 ≤ position p)
    {lo : ℤ} (hlo : lo ≤ p.1) :
    partition (halfWeights bulk boundary) p q - partition (dirichletWeights bulk) p q =
      ∑ j ∈ Finset.Icc lo q.2, firstDiagonalPrefix bulk j (stepCount p q) p *
        partition (halfWeights bulk boundary) (j, j) q := by
  let H := halfWeights bulk boundary
  let D := dirichletWeights bulk
  let J := Finset.Icc lo q.2
  let goal (n : ℕ) (p : Site) :=
    partition H p q - partition D p q =
      ∑ j ∈ J, firstDiagonalPrefix bulk j n p * partition H (j, j) q
  have hWall (n : ℕ) (i : ℤ) (hi : lo ≤ i) : goal n (i, i) := by
    unfold goal
    rw [partition_eq_zero_of_start_weight (w := D) (p := (i, i)) (dirichletWeights_eq_zero bulk le_rfl),
      sub_zero]
    simp_rw [firstDiagonalPrefix_at_wall, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    by_cases hJ : i ∈ J
    · simp [hJ]
    · rw [ite_eq_right hJ]
      exact partition_eq_zero_of_not_le H fun h ↦ hJ (Finset.mem_Icc.2 ⟨hi, h.2⟩)
  have hrec (n : ℕ) : ∀ p : Site, stepCount p q = n → 0 ≤ position p → lo ≤ p.1 → goal n p := by
    induction n with
    | zero =>
      intro p hcount hpos hlo'
      rcases (show p.2 ≤ p.1 by simpa only [position, sub_nonneg] using hpos).eq_or_lt with h | h
      · obtain ⟨i,j⟩ := p
        change j = i at h
        subst j
        exact hWall 0 i hlo'
      · unfold goal
        obtain ⟨hH, hD, _⟩ := weights_of_position_pos bulk boundary (sub_pos.mpr h)
        rw [partition_eq_ite_of_stepCount_zero H hcount, partition_eq_ite_of_stepCount_zero D hcount,
          show H p = bulk p from hH, show D p = bulk p from hD, sub_self]
        symm
        apply Finset.sum_eq_zero
        intro j _
        have hneq : p ≠ (j, j) := fun eq ↦ by rw [eq] at h; exact (lt_irrefl _ h)
        simp [firstDiagonalPrefix, hneq]
    | succ n ih =>
      intro p hcount hpos hlo'
      rcases (show p.2 ≤ p.1 by simpa only [position, sub_nonneg] using hpos).eq_or_lt with h | h
      · obtain ⟨i,j⟩ := p
        change j = i at h
        subst j
        exact hWall (n + 1) i hlo'
      · have hlen : 0 < stepCount p q := by omega
        have hstep (b : Bool) : stepCount (step p b) q = n := by
          have hs := stepCount_step_of_pos hlen b
          omega
        have hnext (b : Bool) : 0 ≤ position (step p b) := by
          rw [position_step]
          have hx := (show 0 < position p from sub_pos.mpr h)
          cases b <;> simp <;> omega
        have hloNext (b : Bool) : lo ≤ (step p b).1 := by cases b <;> simp [step] <;> omega
        have hRec₁ := ih (step p true) (hstep true) (hnext true) (hloNext true)
        have hRec₀ := ih (step p false) (hstep false) (hnext false) (hloNext false)
        unfold goal at hRec₁ hRec₀ ⊢
        obtain ⟨hH, hD, _⟩ := weights_of_position_pos bulk boundary (sub_pos.mpr h)
        rw [partition_eq_first_step H hlen, partition_eq_first_step D hlen,
          show H p = bulk p from hH, show D p = bulk p from hD, ← mul_sub,
          show partition H (step p true) q + partition H (step p false) q -
              (partition D (step p true) q + partition D (step p false) q) =
            (partition H (step p true) q - partition D (step p true) q) +
              (partition H (step p false) q - partition D (step p false) q) by ring,
          hRec₁, hRec₀, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [firstDiagonalPrefix, ite_eq_right (ne_of_gt h)]
        ring
  exact hrec (stepCount p q) p rfl hp hlo

/-- The complete first-diagonal identity in (5.3), for any two half-line sites. -/
theorem partition_fold_first_diagonal (bulk : Site → ℝ) (boundary : ℤ → ℝ)
    {p q : Site} (hp : 0 ≤ position p) (hq : 0 ≤ position q) :
    let A j := firstDiagonalPrefix bulk j (stepCount p q) p
    let J := Finset.Icc p.1 q.2
    (partition (halfWeights bulk boundary) p q - partition (dirichletWeights bulk) p q =
      ∑ j ∈ J, A j * partition (halfWeights bulk boundary) (j, j) q) ∧
    ((∑ j ∈ J, A j * partition (halfWeights bulk boundary) (j, j) q) =
      2 * ∑ j ∈ J, A j * partition (symmetricWeights bulk boundary) (j, j) q.swap) ∧
    ((∑ j ∈ J, A j * partition (symmetricWeights bulk boundary) (j, j) q.swap) =
      partition (symmetricWeights bulk boundary) p q.swap) := by
  intro A J
  have h₁ := partition_half_sub_dirichlet_eq_sum_firstDiagonalPrefix bulk boundary (q := q) hp (le_refl p.1)
  have h₂ : (∑ j ∈ J, A j * partition (halfWeights bulk boundary) (j, j) q) =
      2 * ∑ j ∈ J, A j * partition (symmetricWeights bulk boundary) (j, j) q.swap := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(partition_half_eq_two_symmetric_of_diagonal bulk boundary j hq).2]
    ring
  refine ⟨h₁, h₂, ?_⟩
  have h := partition_half_sub_dirichlet_eq_two_symmetric_swap bulk boundary hp hq
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (h₂.symm.trans (h₁.symm.trans h))

/-- The folded identity at the precise endpoints used in (5.3). -/
theorem partition_fold_shift_endpoints (bulk : Site → ℝ) (boundary : ℤ → ℝ)
    (P Q : ℤ) (k : ℕ) :
    let p : Site := (P + k, P - k)
    let q : Site := (Q + k, Q - k)
    partition (halfWeights bulk boundary) p q - partition (dirichletWeights bulk) p q =
      2 * partition (symmetricWeights bulk boundary) p q.swap := by
  intro p q
  apply partition_half_sub_dirichlet_eq_two_symmetric_swap
  · simp only [p, position]
    omega
  · simp only [q, position]
    omega

end HalfSpaceKPZ.Polymer
