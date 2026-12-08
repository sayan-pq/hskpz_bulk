import SixVertexJams.FourFunctions
import SixVertexJams.Local
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.DeriveFintype

open scoped BigOperators

namespace SixVertexJams.RowBridge

noncomputable section

/-- `m + 1` ranks, `n` transitions and `B` possible column values. -/
abbrev Array (m n B : ℕ) := Fin (m + 1) × Fin (n + 1) → Fin B

/-- A finite array uses actual integer columns starting at the common origin. -/
def column {B : ℕ} (origin : ℤ) (x : Fin B) : ℤ := origin + (x.val : ℤ)

private theorem column_monotone {B : ℕ} (origin : ℤ) : Monotone (@column B origin) := by
  intro x y h
  unfold column
  exact add_le_add_right (show (x.val : ℤ) ≤ (y.val : ℤ) by exact_mod_cast (show x.val ≤ y.val from h)) _

/-- The activation masks are indexed by factor. A contact index `t` designates
    the transition from `t.castSucc` to `t.succ`. -/
structure Wall (n : ℕ) where
  height : Fin (n + 1) → ℤ
  orderActive : Fin (n + 1) → Bool
  contactActive : Fin n → Bool

namespace Wall

/-- The wall with every factor inactive. -/
def absent (n : ℕ) : Wall n := ⟨fun _ => 0, fun _ => false, fun _ => false⟩

/-- Height read by an active ordering factor. -/
def orderAt {n : ℕ} (wall : Wall n) (t : Fin (n + 1)) : Option ℤ :=
  if wall.orderActive t then some (wall.height t) else none

/-- A lower-wall contact uses the later wall height. -/
def lowerContactAt {n : ℕ} (wall : Wall n) (t : Fin n) : Option ℤ :=
  if wall.contactActive t then some (wall.height t.succ) else none

/-- An upper-wall contact uses the preceding wall height, even when the
    ordering factor at the preceding row is inactive. -/
def upperContactAt {n : ℕ} (wall : Wall n) (t : Fin n) : Option ℤ :=
  if wall.contactActive t then some (wall.height t.castSucc) else none

end Wall

/-- Endpoints and possible walls in the row-bridge law of Section 2.2. -/
structure Data (m n B : ℕ) where
  start : Fin (m + 1) → Fin B
  finish : Fin (m + 1) → Fin B
  lower : Wall n
  upper : Wall n

/-- A lower constraint can be added or raised. -/
def LowerLe (a b : Option ℤ) : Prop :=
  ∀ u, a = some u → ∃ v, b = some v ∧ u ≤ v

/-- An upper constraint can be removed or raised. -/
def UpperLe (a b : Option ℤ) : Prop :=
  ∀ v, b = some v → ∃ u, a = some u ∧ u ≤ v

/-- The comparison hypotheses of Lemma 2.2, checked separately at every factor. -/
structure Data.Ordered {m n B : ℕ} (low high : Data m n B) : Prop where
  start : ∀ j, low.start j ≤ high.start j
  finish : ∀ j, low.finish j ≤ high.finish j
  lowerOrder : ∀ t, LowerLe (low.lower.orderAt t) (high.lower.orderAt t)
  upperOrder : ∀ t, UpperLe (low.upper.orderAt t) (high.upper.orderAt t)
  lowerContact : ∀ t, LowerLe (low.lower.lowerContactAt t) (high.lower.lowerContactAt t)
  upperContact : ∀ t, UpperLe (low.upper.upperContactAt t) (high.upper.upperContactAt t)

/-- The separate weight factors in a row bridge. Rank `0` is rightmost. -/
inductive Factor (m n : ℕ)
  | start (j : Fin (m + 1))
  | finish (j : Fin (m + 1))
  | step (j : Fin (m + 1)) (t : Fin n)
  | order (j : Fin m) (t : Fin (n + 1))
  | contact (j : Fin m) (t : Fin n)
  | lowerOrder (t : Fin (n + 1))
  | upperOrder (t : Fin (n + 1))
  | lowerContact (t : Fin n)
  | upperContact (t : Fin n)
  deriving DecidableEq, Fintype

private def optionalLower (eta : ℝ) (wall : Option ℤ) (x : ℤ) : ℝ :=
  match wall with
  | none => 1
  | some y => contactPair eta y x

private def optionalUpper (eta : ℝ) (wall : Option ℤ) (x : ℤ) : ℝ :=
  match wall with
  | none => 1
  | some y => contactPair eta x y

private theorem contact_nonneg {eta : ℝ} (h : 0 ≤ eta) (a b : ℤ) :
    0 ≤ contactPair eta a b := by
  unfold contactPair
  split_ifs
  · exact zero_le_one
  · exact h
  · exact le_rfl

private theorem lower_nonneg {eta : ℝ} (h : 0 ≤ eta) (f : Option ℤ) (x : ℤ) :
    0 ≤ optionalLower eta f x := by
  cases f with
  | none => exact zero_le_one
  | some y => exact contact_nonneg h y x

private theorem upper_nonneg {eta : ℝ} (h : 0 ≤ eta) (g : Option ℤ) (x : ℤ) :
    0 ≤ optionalUpper eta g x := by
  cases g with
  | none => exact zero_le_one
  | some y => exact contact_nonneg h x y

theorem rowKernel_eq_stepPair (W : Weights) (a b : ℤ) :
    rowKernel W (b - a) = stepPair W.straightRatio (W.turnRatio ^ 2) a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hnonneg : 0 ≤ b - a := by omega
    have hstep : (b - a).toNat = (b - a - 1).toNat + 1 := by omega
    rw [rowKernel, if_pos hnonneg, stepPair, if_pos hab, hstep, rowWeight_succ]
  · simp [rowKernel, stepPair]
  · have hneg : ¬ 0 ≤ b - a := by omega
    rw [rowKernel, if_neg hneg, stepPair, if_neg (not_lt_of_ge hba.le), if_neg (ne_of_gt hba)]

theorem contactKernel_eq_contactPair (W : Weights) (a b : ℤ) :
    contactKernel W (b - a) = contactPair W.contactFactor a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hpos : 0 < b - a := by omega
    simp [contactKernel, contactPair, hab, hpos.ne', not_lt_of_ge hpos.le]
  · simp [contactKernel, contactPair]
  · have hneg : b - a < 0 := by omega
    simp [contactKernel, contactPair, hneg, not_lt_of_ge hba.le, ne_of_gt hba]

private theorem rowKernel_nonneg (W : Weights) (d : ℤ) : 0 ≤ rowKernel W d := by
  unfold rowKernel
  split_ifs
  · cases d.toNat with
    | zero => exact W.straightRatio_pos.le
    | succ k => exact mul_nonneg (sq_nonneg _) (pow_nonneg W.straightRatio_pos.le _)
  · exact le_rfl

/-- One factor of the finite row-bridge weight. The step and contact weights
    are (2.1) and (2.2), with the staggered ordering of Section 2.2. -/
def factorWeight {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (k : Factor m n) (x : Array m n B) : ℝ :=
  match k with
  | .start j => if x (j, 0) = D.start j then 1 else 0
  | .finish j => if x (j, Fin.last n) = D.finish j then 1 else 0
  | .step j t => rowKernel W (column origin (x (j, t.succ)) - column origin (x (j, t.castSucc)))
  | .order j t => contactPair 0 (column origin (x (j.succ, t))) (column origin (x (j.castSucc, t)))
  | .contact j t => contactKernel W
      (column origin (x (j.castSucc, t.castSucc)) - column origin (x (j.succ, t.succ)))
  | .lowerOrder t => optionalLower 0 (D.lower.orderAt t) (column origin (x (Fin.last m, t)))
  | .upperOrder t => optionalUpper 0 (D.upper.orderAt t) (column origin (x (0, t)))
  | .lowerContact t => optionalLower W.contactFactor (D.lower.lowerContactAt t)
      (column origin (x (Fin.last m, t.castSucc)))
  | .upperContact t => optionalUpper W.contactFactor (D.upper.upperContactAt t)
      (column origin (x (0, t.succ)))

private theorem indicator_nonneg (p : Prop) [Decidable p] : 0 ≤ (if p then (1 : ℝ) else 0) := by
  split_ifs <;> positivity

theorem factorWeight_nonneg {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (k : Factor m n) (x : Array m n B) : 0 ≤ factorWeight W origin D k x := by
  cases k with
  | start => exact indicator_nonneg _
  | finish => exact indicator_nonneg _
  | step => exact rowKernel_nonneg W _
  | order => exact contact_nonneg le_rfl _ _
  | contact =>
    simp only [factorWeight, contactKernel_eq_contactPair]
    exact contact_nonneg W.contactFactor_pos.le _ _
  | lowerOrder => exact lower_nonneg le_rfl _ _
  | upperOrder => exact upper_nonneg le_rfl _ _
  | lowerContact => exact lower_nonneg W.contactFactor_pos.le _ _
  | upperContact => exact upper_nonneg W.contactFactor_pos.le _ _

private def permits (bound : Option ℤ) (accept : ℤ → Prop) : Prop :=
  ∀ y, bound = some y → accept y

/-- The deterministic support constraint enforced by a factor. Contact
permits equality. Same-row ordering is strict. -/
def factorAllows {m n B : ℕ} (origin : ℤ) (D : Data m n B)
    (k : Factor m n) (x : Array m n B) : Prop :=
  match k with
  | .start j => x (j, 0) = D.start j
  | .finish j => x (j, Fin.last n) = D.finish j
  | .step j t => x (j, t.castSucc) ≤ x (j, t.succ)
  | .order j t => x (j.succ, t) < x (j.castSucc, t)
  | .contact j t => x (j.succ, t.succ) ≤ x (j.castSucc, t.castSucc)
  | .lowerOrder t => permits (D.lower.orderAt t) (· < column origin (x (Fin.last m, t)))
  | .upperOrder t => permits (D.upper.orderAt t) (column origin (x (0, t)) < ·)
  | .lowerContact t => permits (D.lower.lowerContactAt t) (· ≤ column origin (x (Fin.last m, t.castSucc)))
  | .upperContact t => permits (D.upper.upperContactAt t) (column origin (x (0, t.succ)) ≤ ·)

/-- Admissible path arrays have the prescribed endpoints, nondecreasing
paths, and all same-row and staggered nonintersection constraints. -/
def Allowed {m n B : ℕ} (origin : ℤ) (D : Data m n B) (x : Array m n B) : Prop :=
  ∀ k, factorAllows origin D k x

private theorem rowKernel_pos_iff (W : Weights) (d : ℤ) : 0 < rowKernel W d ↔ 0 ≤ d := by
  by_cases hd : 0 ≤ d
  · rw [rowKernel, if_pos hd, iff_true_intro hd, iff_true]
    cases d.toNat with
    | zero => exact W.straightRatio_pos
    | succ k => exact mul_pos (pow_pos W.turnRatio_pos _) (pow_pos W.straightRatio_pos _)
  · simp [rowKernel, hd]

private theorem strictContact_pos_iff (a b : ℤ) : 0 < contactPair 0 a b ↔ a < b := by
  by_cases h : a < b <;> simp [contactPair, h]

private theorem contact_pos_iff {eta : ℝ} (h : 0 < eta) (a b : ℤ) :
    0 < contactPair eta a b ↔ a ≤ b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [contactPair, hab, hab.le]
  · simp [contactPair, h]
  · simp [contactPair, not_lt_of_ge hba.le, ne_of_gt hba, not_le_of_gt hba]

private theorem strictLower_pos_iff (f : Option ℤ) (x : ℤ) :
    0 < optionalLower 0 f x ↔ permits f (· < x) := by
  cases f <;> simp [optionalLower, permits, strictContact_pos_iff]

private theorem strictUpper_pos_iff (g : Option ℤ) (x : ℤ) :
    0 < optionalUpper 0 g x ↔ permits g (x < ·) := by
  cases g <;> simp [optionalUpper, permits, strictContact_pos_iff]

private theorem lower_pos_iff {eta : ℝ} (h : 0 < eta) (f : Option ℤ) (x : ℤ) :
    0 < optionalLower eta f x ↔ permits f (· ≤ x) := by
  cases f <;> simp [optionalLower, permits, contact_pos_iff h]

private theorem upper_pos_iff {eta : ℝ} (h : 0 < eta) (g : Option ℤ) (x : ℤ) :
    0 < optionalUpper eta g x ↔ permits g (x ≤ ·) := by
  cases g <;> simp [optionalUpper, permits, contact_pos_iff h]

private theorem column_le_iff {B : ℕ} (origin : ℤ) (a b : Fin B) :
    column origin a ≤ column origin b ↔ a ≤ b := by
  change origin + (a.val : ℤ) ≤ origin + (b.val : ℤ) ↔ a.val ≤ b.val
  simp

private theorem column_lt_iff {B : ℕ} (origin : ℤ) (a b : Fin B) :
    column origin a < column origin b ↔ a < b := by
  change origin + (a.val : ℤ) < origin + (b.val : ℤ) ↔ a.val < b.val
  simp

private theorem indicator_pos_iff (p : Prop) [Decidable p] :
    0 < (if p then (1 : ℝ) else 0) ↔ p := by
  by_cases h : p <;> simp [h]

/-- Exactly the paths allowed by a factor receive a positive contribution. -/
theorem factorWeight_pos_iff {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (k : Factor m n) (x : Array m n B) :
    0 < factorWeight W origin D k x ↔ factorAllows origin D k x := by
  cases k <;> simp [factorWeight, factorAllows, rowKernel_pos_iff, indicator_pos_iff,
    strictContact_pos_iff, contactKernel_eq_contactPair, contact_pos_iff W.contactFactor_pos,
    strictLower_pos_iff, strictUpper_pos_iff, lower_pos_iff W.contactFactor_pos,
    upper_pos_iff W.contactFactor_pos, column_le_iff, column_lt_iff]

/-- Unnormalized row-bridge weight. -/
def weight {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B) (x : Array m n B) : ℝ :=
  ∏ k : Factor m n, factorWeight W origin D k x

/-- Normalizing constant for a row bridge. -/
def partition {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B) : ℝ :=
  ∑ x : Array m n B, weight W origin D x

/-- Point mass of a row bridge with positive normalizing constant. -/
def mass {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B) (x : Array m n B) : ℝ :=
  weight W origin D x / partition W origin D

/-- Probability of an event for the normalized row-bridge law. -/
def eventProbability {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (E : Array m n B → Prop) [DecidablePred E] : ℝ :=
  (∑ x ∈ Finset.univ.filter E, weight W origin D x) / partition W origin D

theorem weight_nonneg {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (x : Array m n B) : 0 ≤ weight W origin D x :=
  Finset.prod_nonneg fun k _ => factorWeight_nonneg W origin D k x

/-- Positive-weight support is precisely the set of admissible array paths. -/
theorem weight_pos_iff {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (x : Array m n B) : 0 < weight W origin D x ↔ Allowed origin D x := by
  constructor
  · intro h k
    have hnonzero : ∀ k : Factor m n, k ∈ Finset.univ → factorWeight W origin D k x ≠ 0 :=
      Finset.prod_ne_zero_iff.mp h.ne'
    exact (factorWeight_pos_iff W origin D k x).mp
      (lt_of_le_of_ne (factorWeight_nonneg W origin D k x) (hnonzero k (Finset.mem_univ k)).symm)
  · intro h
    exact Finset.prod_pos fun k _ => (factorWeight_pos_iff W origin D k x).mpr (h k)

theorem partition_nonneg {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B) :
    0 ≤ partition W origin D :=
  Finset.sum_nonneg fun x _ => weight_nonneg W origin D x

theorem partition_pos_iff {m n B : ℕ} {W : Weights} {origin : ℤ} {D : Data m n B} :
    0 < partition W origin D ↔ ∃ x, 0 < weight W origin D x := by
  rw [partition, Finset.sum_pos_iff_of_nonneg (fun x _ => weight_nonneg W origin D x)]
  simp

theorem partition_pos_iff_feasible {m n B : ℕ} {W : Weights} {origin : ℤ} {D : Data m n B} :
    0 < partition W origin D ↔ ∃ x, Allowed origin D x := by
  simp only [partition_pos_iff, weight_pos_iff]

theorem mass_nonneg {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B) (x : Array m n B) :
    0 ≤ mass W origin D x :=
  div_nonneg (weight_nonneg W origin D x) (partition_nonneg W origin D)

theorem sum_mass {m n B : ℕ} {W : Weights} {origin : ℤ} {D : Data m n B}
    (h : 0 < partition W origin D) : ∑ x : Array m n B, mass W origin D x = 1 := by
  simp only [mass, ← Finset.sum_div]
  exact div_self (ne_of_gt h)

theorem eventProbability_eq_sum_mass {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (E : Array m n B → Prop) [DecidablePred E] :
    eventProbability W origin D E = ∑ x ∈ Finset.univ.filter E, mass W origin D x := by
  simp only [eventProbability, mass, ← Finset.sum_div]

private theorem contact_monotone {eta : ℝ} (h0 : 0 ≤ eta) (h1 : eta ≤ 1) (a : ℤ) :
    Monotone (contactPair eta a) := by
  intro b c hbc
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp [contactPair, hab, hab.trans_le hbc]
  · rcases hbc.eq_or_lt with rfl | hbc
    · exact le_rfl
    · simpa [contactPair, hbc] using h1
  · have hzero : contactPair eta a b = 0 := by
      simp [contactPair, not_lt_of_ge hba.le, ne_of_gt hba]
    rw [hzero]
    exact contact_nonneg h0 a c

private theorem contact_neg_swap (eta : ℝ) (a b : ℤ) :
    contactPair eta (-b) (-a) = contactPair eta a b := by
  simp [contactPair, eq_comm]

private theorem contact_antitone {eta : ℝ} (h0 : 0 ≤ eta) (h1 : eta ≤ 1) (c : ℤ) :
    Antitone (fun a => contactPair eta a c) := by
  intro a b hab
  simpa only [contact_neg_swap] using contact_monotone h0 h1 (-c) (neg_le_neg hab)

private theorem optionalLower_lattice {eta : ℝ} (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    {low high : Option ℤ} (h : LowerLe low high) (x y : ℤ) :
    optionalLower eta low x * optionalLower eta high y ≤
      optionalLower eta low (min x y) * optionalLower eta high (max x y) := by
  cases low with
  | none =>
    cases high with
    | none => exact le_rfl
    | some b =>
      simpa only [optionalLower, one_mul] using
        addedLowerWall_lattice (contact_monotone h0 h1 b) x y
  | some a =>
    obtain ⟨b, rfl, hab⟩ := h a rfl
    exact totallyPositive2_raiseLowerWall (contactPair_totallyPositive2 h0 h1) hab x y

private theorem optionalUpper_lattice {eta : ℝ} (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    {low high : Option ℤ} (h : UpperLe low high) (x y : ℤ) :
    optionalUpper eta low x * optionalUpper eta high y ≤
      optionalUpper eta low (min x y) * optionalUpper eta high (max x y) := by
  cases high with
  | none =>
    cases low with
    | none => exact le_rfl
    | some a =>
      simpa only [optionalUpper, mul_one] using
        removedUpperWall_lattice (contact_antitone h0 h1 a) x y
  | some b =>
    obtain ⟨a, rfl, hab⟩ := h b rfl
    exact totallyPositive2_raiseUpperWall (contactPair_totallyPositive2 h0 h1) hab x y

private theorem column_inf {m n B : ℕ} (origin : ℤ) (x y : Array m n B)
    (q : Fin (m + 1) × Fin (n + 1)) :
    column origin ((x ⊓ y) q) = min (column origin (x q)) (column origin (y q)) :=
  (column_monotone origin).map_min

private theorem column_sup {m n B : ℕ} (origin : ℤ) (x y : Array m n B)
    (q : Fin (m + 1) × Fin (n + 1)) :
    column origin ((x ⊔ y) q) = max (column origin (x q)) (column origin (y q)) :=
  (column_monotone origin).map_max

/-- Ordered endpoint and wall data imply the lattice comparison at every
factor of the row-bridge weight. -/
theorem factorWeight_lattice {m n B : ℕ} (W : Weights) (hW : W.admissible) (origin : ℤ)
    {low high : Data m n B} (h : low.Ordered high) (k : Factor m n) (x y : Array m n B) :
    factorWeight W origin low k x * factorWeight W origin high k y ≤
      factorWeight W origin low k (x ⊓ y) * factorWeight W origin high k (x ⊔ y) := by
  have hContact0 := W.contactFactor_pos.le
  have hContact1 : W.contactFactor ≤ 1 := by
    have hRatio : W.a / W.c ≤ 1 := (div_le_iff₀ W.c_pos).mpr (by simpa using hW.1)
    simpa only [Weights.contactFactor, one_pow] using
      pow_le_pow_left₀ (div_pos W.a_pos W.c_pos).le hRatio 2
  have hStrict : TotallyPositive2 (contactPair 0) := contactPair_totallyPositive2 le_rfl zero_le_one
  cases k with
  | start j => exact endpoint_lattice (h.start j) _ _
  | finish j => exact endpoint_lattice (h.finish j) _ _
  | step j t =>
    have hRatio : W.straightRatio ≤ W.turnRatio := div_le_div_of_nonneg_right hW.2 W.a_pos.le
    have hStep := stepPair_totallyPositive2 W.straightRatio_pos.le (sq_nonneg _)
      (pow_le_pow_left₀ W.straightRatio_pos.le hRatio 2)
    simp only [factorWeight, rowKernel_eq_stepPair, column_inf, column_sup]
    exact totallyPositive2_lattice hStep _ _ _ _
  | order j t =>
    simp only [factorWeight, column_inf, column_sup]
    exact totallyPositive2_lattice hStrict _ _ _ _
  | contact j t =>
    simp only [factorWeight, contactKernel_eq_contactPair, column_inf, column_sup]
    exact totallyPositive2_lattice (contactPair_totallyPositive2 hContact0 hContact1) _ _ _ _
  | lowerOrder t =>
    simp only [factorWeight, column_inf, column_sup]
    exact optionalLower_lattice le_rfl zero_le_one (h.lowerOrder t) _ _
  | upperOrder t =>
    simp only [factorWeight, column_inf, column_sup]
    exact optionalUpper_lattice le_rfl zero_le_one (h.upperOrder t) _ _
  | lowerContact t =>
    simp only [factorWeight, column_inf, column_sup]
    exact optionalLower_lattice hContact0 hContact1 (h.lowerContact t) _ _
  | upperContact t =>
    simp only [factorWeight, column_inf, column_sup]
    exact optionalUpper_lattice hContact0 hContact1 (h.upperContact t) _ _

/-- The lattice weight comparison from the proof of Lemma 2.2. -/
theorem weight_lattice {m n B : ℕ} (W : Weights) (hW : W.admissible) (origin : ℤ)
    {low high : Data m n B} (h : low.Ordered high) (x y : Array m n B) :
    weight W origin low x * weight W origin high y ≤
      weight W origin low (x ⊓ y) * weight W origin high (x ⊔ y) :=
  productWeight_lattice Finset.univ (factorWeight W origin low) (factorWeight W origin high)
    (fun k _ => factorWeight_nonneg W origin low k)
    (fun k _ => factorWeight_nonneg W origin high k)
    (fun k _ => factorWeight_lattice W hW origin h k) x y

/-- Lemma 2.2 for increasing events of finite row bridges with positive partition functions. -/
theorem stochasticDomination {m n B : ℕ} (W : Weights) (hW : W.admissible) (origin : ℤ)
    {low high : Data m n B} (h : low.Ordered high)
    (hLow : 0 < partition W origin low) (hHigh : 0 < partition W origin high)
    (E : Array m n B → Prop) [DecidablePred E]
    (hE : ∀ ⦃x y⦄, x ≤ y → E x → E y) :
    eventProbability W origin low E ≤ eventProbability W origin high E :=
  latticeStochasticDomination (weight W origin low) (weight W origin high)
    (weight_nonneg W origin low) (weight_nonneg W origin high) hLow hHigh
    (weight_lattice W hW origin h) E hE

private def Factor.IsStep {m n : ℕ} : Factor m n → Prop
  | .step _ _ => True
  | _ => False

private instance {m n : ℕ} : DecidablePred (@Factor.IsStep m n) := by
  intro k
  cases k <;> unfold Factor.IsStep <;> infer_instance

private def stepEmbedding (m n : ℕ) : (Fin (m + 1) × Fin n) ↪ Factor m n :=
  ⟨fun p => .step p.1 p.2, fun a b h => by
    rcases a with ⟨j, t⟩
    rcases b with ⟨j', t'⟩
    injection h with hj ht
    exact Prod.ext hj ht⟩

private theorem stepFactor_product {m n : ℕ} (f : Factor m n → ℝ) :
    (∏ k ∈ Finset.univ.filter Factor.IsStep, f k) =
      ∏ j : Fin (m + 1), ∏ t : Fin n, f (.step j t) := by
  classical
  have heq : Finset.univ.filter (@Factor.IsStep m n) = (Finset.univ.map (stepEmbedding m n)) := by
    ext k
    cases k <;> simp [Factor.IsStep, stepEmbedding,Function.Embedding.coeFn_mk]
    exact ⟨_,_,rfl⟩
  rw [heq, Finset.prod_map]
  exact Fintype.prod_prod_type (fun p => f (.step p.1 p.2))

private def nonStepWeight {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (x : Array m n B) : ℝ := by
  classical
  exact ∏ k ∈ Finset.univ with ¬k.IsStep, factorWeight W origin D k x

private theorem weight_eq_prod_rows {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (x : Array m n B) : weight W origin D x = nonStepWeight W origin D x *
      ∏ j : Fin (m + 1), ∏ t : Fin n, factorWeight W origin D (.step j t) x := by
  classical
  rw [← stepFactor_product (factorWeight W origin D · x)]
  exact (Finset.prod_filter_not_mul_prod_filter Finset.univ Factor.IsStep
    (factorWeight W origin D · x)).symm

private def rankValues {m n B : ℕ} (x : Array m n B) (j : Fin (m + 1)) (i : ℕ) : ℕ :=
  (x (j, ⟨min i n, Nat.lt_succ_of_le (min_le_right i n)⟩)).val

private theorem rankValues_at {m n B : ℕ} (x : Array m n B) (j : Fin (m + 1))
    (t : Fin (n + 1)) : rankValues x j t.val = (x (j, t)).val := by
  simp only [rankValues, Nat.min_eq_left (Nat.le_of_lt_succ t.isLt)]

private theorem factorWeight_step_eq {m n B : ℕ} (W : Weights) (origin : ℤ) (D : Data m n B)
    (x : Array m n B) (j : Fin (m + 1)) (t : Fin n)
    (h : x (j, t.castSucc) ≤ x (j, t.succ)) :
    factorWeight W origin D (.step j t) x = rowWeight W ((x (j, t.succ)).val - (x (j, t.castSucc)).val) := by
  have hc := sub_nonneg.mpr ((column_le_iff origin _ _).mpr h)
  have hn : (x (j, t.castSucc)).val ≤ (x (j, t.succ)).val := h
  simp only [factorWeight, rowKernel, if_pos hc]
  congr 1
  unfold column
  omega

private def rankTilt {m n B : ℕ} (W : Weights) (lam : ℝ) (D : Data m n B) (j : Fin (m + 1)) : ℝ :=
  (W.straightRatio * Real.exp (rowFreeEnergy W lam)) ^ n *
    (W.straightRatio * Real.exp lam) ^ ((D.finish j).val - (D.start j).val)

private theorem rankStepProduct {m n B : ℕ} (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (origin : ℤ) (D : Data m n B) (x : Array m n B) (hAllowed : Allowed origin D x)
    (j : Fin (m + 1)) :
    (∏ t : Fin n, factorWeight W origin D (.step j t) x) = rankTilt W lam D j *
      ∏ t : Fin n, stepMass W lam ((x (j, t.succ)).val - (x (j, t.castSucc)).val) := by
  have hOrder : Monotone (fun t : Fin (n + 1) => x (j, t)) :=
    Fin.monotone_iff_le_succ.mpr fun t => hAllowed (.step j t)
  have hRank : Monotone (rankValues x j) := fun i k hik =>
    hOrder (show min i n ≤ min k n from min_le_min_right n hik)
  have hStart : rankValues x j 0 = (D.start j).val :=
    (rankValues_at x j 0).trans (congrArg Fin.val (hAllowed (.start j)))
  have hFinish : rankValues x j n = (D.finish j).val :=
    (rankValues_at x j (Fin.last n)).trans (congrArg Fin.val (hAllowed (.finish j)))
  have hPrev (t : Fin n) : rankValues x j t.val = (x (j, t.castSucc)).val :=
    rankValues_at x j t.castSucc
  have hNext (t : Fin n) : rankValues x j (t.val + 1) = (x (j, t.succ)).val :=
    rankValues_at x j t.succ
  have h := rowWeight_bridge_product W hLam (rankValues x j) hRank n
  simp only [Finset.prod_range, hPrev, hNext, hStart, hFinish] at h
  simp only [rankTilt]
  rw [← h]
  exact Finset.prod_congr rfl fun t _ => factorWeight_step_eq W origin D x j t (hAllowed (.step j t))

/-- The change in the unnormalized row-bridge law from the exponential tilt
depends only on its endpoints. -/
def tiltConstant {m n B : ℕ} (W : Weights) (lam : ℝ) (D : Data m n B) : ℝ :=
  ∏ j : Fin (m + 1), rankTilt W lam D j

theorem tiltConstant_pos {m n B : ℕ} (W : Weights) (lam : ℝ) (D : Data m n B) :
    0 < tiltConstant W lam D := by
  have := W.straightRatio_pos
  apply Finset.prod_pos
  intro j _
  unfold rankTilt
  positivity

/-- Product of independent tilted walk step masses reweighted by all of
the boundary and nonintersection factors, with invalid paths excluded. -/
def tiltedWeight {m n B : ℕ} (W : Weights) (lam : ℝ) (origin : ℤ) (D : Data m n B)
    (x : Array m n B) : ℝ := by
  classical
  exact if Allowed origin D x then nonStepWeight W origin D x *
    ∏ j : Fin (m + 1), ∏ t : Fin n,
      stepMass W lam ((x (j, t.succ)).val - (x (j, t.castSucc)).val)
    else 0

theorem weight_eq_tiltedWeight {m n B : ℕ} (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (origin : ℤ) (D : Data m n B) (x : Array m n B) :
    weight W origin D x = tiltConstant W lam D * tiltedWeight W lam origin D x := by
  classical
  by_cases hx : Allowed origin D x
  · rw [tiltedWeight, if_pos hx, weight_eq_prod_rows]
    simp_rw [rankStepProduct W hLam origin D x hx]
    rw [Finset.prod_mul_distrib, mul_left_comm]
    rfl
  · have hzero : weight W origin D x = 0 := le_antisymm
      (le_of_not_gt fun hp => hx ((weight_pos_iff W origin D x).mp hp)) (weight_nonneg W origin D x)
    rw [tiltedWeight, if_neg hx, mul_zero, hzero]

/-- The normalized product of tilted step masses with the row-bridge constraints. -/
def tiltedMass {m n B : ℕ} (W : Weights) (lam : ℝ) (origin : ℤ) (D : Data m n B)
    (x : Array m n B) : ℝ :=
  tiltedWeight W lam origin D x / ∑ y : Array m n B, tiltedWeight W lam origin D y

/-- Exponential tilting leaves the normalized row bridge unchanged. -/
theorem mass_eq_tiltedMass {m n B : ℕ} (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (origin : ℤ) (D : Data m n B) (x : Array m n B) :
    mass W origin D x = tiltedMass W lam origin D x := by
  unfold mass tiltedMass partition
  simp_rw [weight_eq_tiltedWeight W hLam]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (ne_of_gt (tiltConstant_pos W lam D))]

/-- On a free scalar bridge, every factor apart from the tilted increments is one. -/
theorem tiltedWeight_freeScalar {n B : ℕ} (W : Weights) (lam : ℝ) (origin : ℤ)
    (D : Data 0 n B) (hLower : D.lower = Wall.absent n) (hUpper : D.upper = Wall.absent n)
    (x : Array 0 n B) (hx : Allowed origin D x) :
    tiltedWeight W lam origin D x =
      ∏ t : Fin n, stepMass W lam ((x (0, t.succ)).val - (x (0, t.castSucc)).val) := by
  classical
  have hNonStep : nonStepWeight W origin D x = 1 := by
    unfold nonStepWeight
    apply Finset.prod_eq_one
    intro k hk
    cases k with
    | start j => exact if_pos (hx (.start j))
    | finish j => exact if_pos (hx (.finish j))
    | step j t => exact ((Finset.mem_filter.mp hk).2 trivial).elim
    | order j _ | contact j _ => exact Fin.elim0 j
    | lowerOrder t | lowerContact t => rw [factorWeight, hLower]; rfl
    | upperOrder t | upperContact t => rw [factorWeight, hUpper]; rfl
  rw [tiltedWeight, if_pos hx, hNonStep, one_mul]
  let f (j : Fin 1) := ∏ t : Fin n, stepMass W lam ((x (j, t.succ)).val - (x (j, t.castSucc)).val)
  exact Fin.prod_univ_one f

end

end SixVertexJams.RowBridge
