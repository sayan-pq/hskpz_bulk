import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SixVertexJams

noncomputable section

/-- The three positive vertex weights in Definition 1.1. -/
structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c

namespace Weights

def admissible (W : Weights) : Prop := W.a ≤ W.c ∧ W.b ≤ W.c

def scale (W : Weights) (t : ℝ) (ht : 0 < t) : Weights :=
  ⟨t * W.a, t * W.b, t * W.c, mul_pos ht W.a_pos, mul_pos ht W.b_pos,
    mul_pos ht W.c_pos⟩

def swap (W : Weights) : Weights :=
  ⟨W.b, W.a, W.c, W.b_pos, W.a_pos, W.c_pos⟩

def straightRatio (W : Weights) : ℝ := W.b / W.a

def turnRatio (W : Weights) : ℝ := W.c / W.a

def contactFactor (W : Weights) : ℝ := (W.a / W.c) ^ 2

theorem straightRatio_pos (W : Weights) : 0 < W.straightRatio :=
  div_pos W.b_pos W.a_pos

theorem turnRatio_pos (W : Weights) : 0 < W.turnRatio :=
  div_pos W.c_pos W.a_pos

theorem contactFactor_pos (W : Weights) : 0 < W.contactFactor :=
  pow_pos (div_pos W.a_pos W.c_pos) _

theorem normalized_contact (W : Weights) :
    W.turnRatio ^ 2 * W.contactFactor = 1 := by
  unfold turnRatio contactFactor
  field_simp [ne_of_gt W.a_pos, ne_of_gt W.c_pos]

def anisotropy (W : Weights) : ℝ :=
  (W.a ^ 2 + W.b ^ 2 - W.c ^ 2) / (2 * W.a * W.b)

theorem anisotropy_le_half (W : Weights) (h : W.admissible) :
    W.anisotropy ≤ 1 / 2 := by
  have hden : 0 < 2 * W.a * W.b := mul_pos (mul_pos (by norm_num) W.a_pos) W.b_pos
  unfold anisotropy
  apply (div_le_iff₀ hden).mpr
  rcases le_total W.a W.b with hab | hba
  · nlinarith [mul_nonneg W.a_pos.le (sub_nonneg.mpr hab),
      mul_nonneg (sub_nonneg.mpr h.2) (add_nonneg W.c_pos.le W.b_pos.le)]
  · nlinarith [mul_nonneg W.b_pos.le (sub_nonneg.mpr hba),
      mul_nonneg (sub_nonneg.mpr h.1) (add_nonneg W.c_pos.le W.a_pos.le)]

end Weights

/-- The west, south, east and north occupation bits around a vertex. -/
structure Occupation where
  west : Bool
  south : Bool
  east : Bool
  north : Bool
  deriving DecidableEq

namespace Occupation

def Ice (o : Occupation) : Prop :=
  o.west.toNat + o.south.toNat = o.east.toNat + o.north.toNat

def reflectColumns (o : Occupation) : Occupation :=
  ⟨!o.east, o.south, !o.west, o.north⟩

def reflectRows (o : Occupation) : Occupation :=
  ⟨o.west, !o.north, o.east, !o.south⟩

def reflectAntiDiagonal (o : Occupation) : Occupation :=
  ⟨o.north, o.east, o.south, o.west⟩

/-- The weight of an ice state. Values on non-ice occupations are unused. -/
def weight (o : Occupation) (W : Weights) : ℝ :=
  if o.west = o.east then
    if o.west = o.south then W.a else W.b
  else W.c

theorem weight_pos (o : Occupation) (W : Weights) : 0 < o.weight W := by
  unfold weight
  split_ifs <;> first | exact W.a_pos | exact W.b_pos | exact W.c_pos

theorem weight_scale (o : Occupation) (W : Weights) (t : ℝ) (ht : 0 < t) :
    o.weight (W.scale t ht) = t * o.weight W := by
  unfold weight
  split_ifs <;> rfl

theorem reflectColumns_ice (o : Occupation) (h : o.Ice) : o.reflectColumns.Ice := by
  rcases o with ⟨w, s, e, n⟩
  cases w <;> cases s <;> cases e <;> cases n <;>
    simp_all [Ice, reflectColumns, Bool.toNat]

theorem reflectRows_ice (o : Occupation) (h : o.Ice) : o.reflectRows.Ice := by
  rcases o with ⟨w, s, e, n⟩
  cases w <;> cases s <;> cases e <;> cases n <;>
    simp_all [Ice, reflectRows, Bool.toNat]

theorem reflectAntiDiagonal_ice (o : Occupation) (h : o.Ice) :
    o.reflectAntiDiagonal.Ice := by
  rcases o with ⟨w, s, e, n⟩
  cases w <;> cases s <;> cases e <;> cases n <;>
    simp_all [Ice, reflectAntiDiagonal, Bool.toNat]

theorem reflectColumns_weight (o : Occupation) (h : o.Ice) (W : Weights) :
    (o.reflectColumns).weight W.swap = o.weight W := by
  rcases o with ⟨w, s, e, n⟩
  cases w <;> cases s <;> cases e <;> cases n <;>
    simp_all [Ice, reflectColumns, weight, Weights.swap, Bool.toNat]

theorem reflectRows_weight (o : Occupation) (h : o.Ice) (W : Weights) :
    (o.reflectRows).weight W.swap = o.weight W := by
  rcases o with ⟨w, s, e, n⟩
  cases w <;> cases s <;> cases e <;> cases n <;>
    simp_all [Ice, reflectRows, weight, Weights.swap, Bool.toNat]

theorem reflectAntiDiagonal_weight (o : Occupation) (h : o.Ice) (W : Weights) :
    (o.reflectAntiDiagonal).weight W = o.weight W := by
  rcases o with ⟨w, s, e, n⟩
  cases w <;> cases s <;> cases e <;> cases n <;>
    simp_all [Ice, reflectAntiDiagonal, weight, Bool.toNat]

end Occupation

/-- The six vertex states, where a full vertex resolves into two turns. -/
inductive Vertex
  | empty
  | full
  | horizontal
  | vertical
  | westToNorth
  | southToEast
  deriving DecidableEq

namespace Vertex

def occupation : Vertex → Occupation
  | .empty => ⟨false, false, false, false⟩
  | .full => ⟨true, true, true, true⟩
  | .horizontal => ⟨true, false, true, false⟩
  | .vertical => ⟨false, true, false, true⟩
  | .westToNorth => ⟨true, false, false, true⟩
  | .southToEast => ⟨false, true, true, false⟩

theorem occupation_ice (v : Vertex) : v.occupation.Ice := by
  cases v <;> simp [occupation, Occupation.Ice, Bool.toNat]

theorem occupation_injective : Function.Injective occupation := by
  intro v v' h
  cases v <;> cases v' <;> simp_all [occupation]

theorem occupation_surjective (o : Occupation) (h : o.Ice) :
    ∃ v : Vertex, v.occupation = o := by
  rcases o with ⟨w, s, e, n⟩
  cases w <;> cases s <;> cases e <;> cases n <;>
    first
    | exact ⟨.empty, rfl⟩
    | exact ⟨.full, rfl⟩
    | exact ⟨.horizontal, rfl⟩
    | exact ⟨.vertical, rfl⟩
    | exact ⟨.westToNorth, rfl⟩
    | exact ⟨.southToEast, rfl⟩
    | simp [Occupation.Ice, Bool.toNat] at h

theorem ice_iff_existsUnique (o : Occupation) :
    o.Ice ↔ ∃! v : Vertex, v.occupation = o := by
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := occupation_surjective o h
    exact ⟨v, rfl, fun v' h' => occupation_injective h'⟩
  · rintro ⟨v, rfl, _⟩
    exact occupation_ice v

def weight (W : Weights) (v : Vertex) : ℝ := v.occupation.weight W

@[simp] theorem weight_empty (W : Weights) : weight W .empty = W.a := rfl
@[simp] theorem weight_full (W : Weights) : weight W .full = W.a := rfl
@[simp] theorem weight_horizontal (W : Weights) : weight W .horizontal = W.b := rfl
@[simp] theorem weight_vertical (W : Weights) : weight W .vertical = W.b := rfl
@[simp] theorem weight_westToNorth (W : Weights) : weight W .westToNorth = W.c := rfl
@[simp] theorem weight_southToEast (W : Weights) : weight W .southToEast = W.c := rfl

end Vertex

/-- Horizontal edges have a row and a column cut. Vertical edges have a row
cut and a column. This representation identifies the two uses of every shared edge. -/
abbrev Edges (N : ℕ) :=
  (Fin N → Fin (N + 1) → Bool) × (Fin (N + 1) → Fin N → Bool)

namespace Edges

abbrev horizontal {N : ℕ} (E : Edges N) := E.1
abbrev vertical {N : ℕ} (E : Edges N) := E.2

def occupation {N : ℕ} (E : Edges N) (row col : Fin N) : Occupation :=
  ⟨E.horizontal row col.castSucc, E.vertical row.castSucc col,
    E.horizontal row col.succ, E.vertical row.succ col⟩

structure DomainWall {N : ℕ} (E : Edges N) : Prop where
  ice : ∀ row col, (E.occupation row col).Ice
  west : ∀ row, E.horizontal row 0 = true
  south : ∀ col, E.vertical 0 col = false
  east : ∀ row, E.horizontal row (Fin.last N) = false
  north : ∀ col, E.vertical (Fin.last N) col = true

/-- The explicit configuration with path j making its only turn at column
N + 1 - j in its entry row. -/
def staircase (N : ℕ) : Edges N :=
  (fun row cut => decide (cut.val + row.val < N),
   fun cut col => decide (N ≤ col.val + cut.val))

theorem staircase_domainWall (N : ℕ) : (staircase N).DomainWall := by
  constructor
  · intro row col
    change
      (decide (col.val + row.val < N)).toNat +
          (decide (N ≤ col.val + row.val)).toNat =
        (decide (col.val + 1 + row.val < N)).toNat +
          (decide (N ≤ col.val + (row.val + 1))).toNat
    have hcollapse (k : ℕ) :
        (decide (k < N)).toNat + (decide (N ≤ k)).toNat = 1 := by
      by_cases h : k < N
      · simp [h, Nat.not_le.mpr h, Bool.toNat]
      · simp [h, Nat.le_of_not_lt h, Bool.toNat]
    rw [show col.val + 1 + row.val = col.val + (row.val + 1) by omega]
    rw [hcollapse, hcollapse]
  · intro row
    simp [staircase, horizontal, row.isLt]
  · intro col
    simp [staircase, vertical, col.isLt]
  · intro row
    simp [staircase, horizontal, show ¬ N + row.val < N by omega]
  · intro col
    simp [staircase, vertical, show N ≤ col.val + N by omega]

/-- The number of occupied vertical edges across a row cut. -/
def verticalCount {N : ℕ} (E : Edges N) (cut : Fin (N + 1)) : ℤ :=
  ∑ col : Fin N, ((E.vertical cut col).toNat : ℤ)

theorem DomainWall.verticalCount_succ {N : ℕ} {E : Edges N}
    (h : E.DomainWall) (row : Fin N) :
    E.verticalCount row.succ = E.verticalCount row.castSucc + 1 := by
  have hb (col : Fin N) :
      ((E.vertical row.succ col).toNat : ℤ) - ((E.vertical row.castSucc col).toNat : ℤ) =
      ((E.horizontal row col.castSucc).toNat : ℤ) - ((E.horizontal row col.succ).toNat : ℤ) := by
    have hx := h.ice row col
    change (E.horizontal row col.castSucc).toNat + (E.vertical row.castSucc col).toNat =
      (E.horizontal row col.succ).toNat + (E.vertical row.succ col).toNat at hx
    omega
  have hs := Fintype.sum_congr _ _ hb
  simp only [Finset.sum_sub_distrib] at hs
  let f : Fin (N + 1) → ℤ := fun cut => (E.horizontal row cut).toNat
  have hw := Fin.sum_univ_succ f
  have he := Fin.sum_univ_castSucc f
  dsimp [f] at hw he
  rw [h.west row] at hw
  rw [h.east row] at he
  unfold verticalCount
  simp [Bool.toNat] at hs hw he ⊢
  linarith

theorem DomainWall.verticalCount_eq {N : ℕ} {E : Edges N}
    (h : E.DomainWall) (cut : Fin (N + 1)) :
    E.verticalCount cut = (cut.val : ℤ) := by
  induction cut using Fin.induction with
  | zero => simp [verticalCount, h.south, Bool.toNat]
  | succ row ih =>
    rw [h.verticalCount_succ row, ih]
    rfl

/-- The west boundary and the ice rule recover all horizontal occupations
from the vertical occupations. -/
theorem eq_of_vertical_eq {N : ℕ} {E₁ E₂ : Edges N}
    (h₁ : E₁.DomainWall) (h₂ : E₂.DomainWall) (hv : E₁.2 = E₂.2) : E₁ = E₂ := by
  apply Prod.ext _ hv
  funext row cut
  change E₁.horizontal row cut = E₂.horizontal row cut
  induction cut using Fin.induction with
  | zero => rw [h₁.west row, h₂.west row]
  | succ col ih =>
    have ice₁ := h₁.ice row col
    have ice₂ := h₂.ice row col
    change (E₁.horizontal row col.castSucc).toNat + (E₁.vertical row.castSucc col).toNat =
      (E₁.horizontal row col.succ).toNat + (E₁.vertical row.succ col).toNat at ice₁
    change (E₂.horizontal row col.castSucc).toNat + (E₂.vertical row.castSucc col).toNat =
      (E₂.horizontal row col.succ).toNat + (E₂.vertical row.succ col).toNat at ice₂
    have vertical_eq (cut : Fin (N + 1)) :
        E₁.vertical cut col = E₂.vertical cut col := congrFun (congrFun hv cut) col
    rw [ih, vertical_eq row.castSucc, vertical_eq row.succ] at ice₁
    have hbit : (E₁.horizontal row col.succ).toNat = (E₂.horizontal row col.succ).toNat := by
      omega
    cases hleft : E₁.horizontal row col.succ <;> cases hright : E₂.horizontal row col.succ <;>
      simp_all [Bool.toNat]

end Edges

/-- A domain-wall six-vertex configuration on an N by N grid. -/
abbrev Configuration (N : ℕ) := { E : Edges N // E.DomainWall }

noncomputable instance {N : ℕ} : Fintype (Configuration N) :=
  Fintype.ofFinite (Configuration N)

namespace Configuration

noncomputable def weight {N : ℕ} (W : Weights) (σ : Configuration N) : ℝ :=
  ∏ u : Fin N × Fin N, (σ.val.occupation u.1 u.2).weight W

theorem weight_pos {N : ℕ} (W : Weights) (σ : Configuration N) :
    0 < weight W σ := by
  exact Finset.prod_pos fun u _ => (σ.val.occupation u.1 u.2).weight_pos W

theorem weight_scale {N : ℕ} (W : Weights) (t : ℝ) (ht : 0 < t)
    (σ : Configuration N) :
    weight (W.scale t ht) σ = t ^ (N * N) * weight W σ := by
  simp [weight, Occupation.weight_scale, Finset.prod_mul_distrib, Finset.prod_const, Fintype.card_prod]

noncomputable def partition (N : ℕ) (W : Weights) : ℝ :=
  ∑ σ : Configuration N, weight W σ

theorem partition_pos (N : ℕ) (W : Weights) : 0 < partition N W := by
  classical
  let σ : Configuration N := ⟨Edges.staircase N, Edges.staircase_domainWall N⟩
  have hσ : σ ∈ (Finset.univ : Finset (Configuration N)) := Finset.mem_univ _
  have hle : weight W σ ≤ partition N W :=
    Finset.single_le_sum (fun x _ => le_of_lt (weight_pos W x)) hσ
  exact lt_of_lt_of_le (weight_pos W σ) hle

theorem partition_scale (N : ℕ) (W : Weights) (t : ℝ) (ht : 0 < t) :
    partition N (W.scale t ht) = t ^ (N * N) * partition N W := by
  simp [partition, weight_scale, Finset.mul_sum]

/-- The probability mass in Definition 1.1. -/
noncomputable def probability {N : ℕ} (W : Weights) (σ : Configuration N) : ℝ :=
  weight W σ / partition N W

theorem sum_probability (N : ℕ) (W : Weights) :
    ∑ σ : Configuration N, probability W σ = 1 := by
  rw [← div_self (ne_of_gt (partition_pos N W))]
  simp only [probability, div_eq_mul_inv, ← Finset.sum_mul, partition]

theorem probability_pos {N : ℕ} (W : Weights) (σ : Configuration N) :
    0 < probability W σ :=
  div_pos (weight_pos W σ) (partition_pos N W)

def pmf (N : ℕ) (W : Weights) : PMF (Configuration N) :=
  PMF.ofFintype (fun σ => ENNReal.ofReal (probability W σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => (probability_pos W σ).le),
      sum_probability, ENNReal.ofReal_one])

@[simp] theorem pmf_apply {N : ℕ} (W : Weights) (σ : Configuration N) :
    pmf N W σ = ENNReal.ofReal (probability W σ) := rfl

theorem probability_scale {N : ℕ} (W : Weights) (t : ℝ) (ht : 0 < t)
    (σ : Configuration N) :
    probability (W.scale t ht) σ = probability W σ := by
  unfold probability
  rw [weight_scale W t ht, partition_scale N W t ht]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (ne_of_gt ht))

end Configuration

namespace Edges

def reflectColumns {N : ℕ} (E : Edges N) : Edges N :=
  (fun row cut => !E.horizontal row cut.rev, fun cut col => E.vertical cut col.rev)

def reflectRows {N : ℕ} (E : Edges N) : Edges N :=
  (fun row cut => E.horizontal row.rev cut, fun cut col => !E.vertical cut.rev col)

def reflectAntiDiagonal {N : ℕ} (E : Edges N) : Edges N :=
  (fun row cut => E.vertical cut.rev row.rev, fun cut col => E.horizontal col.rev cut.rev)

theorem occupy_reflectColumns {N : ℕ} (E : Edges N) (row col : Fin N) :
    (E.reflectColumns).occupation row col =
      (E.occupation row col.rev).reflectColumns := by
  simp [occupation, reflectColumns, Occupation.reflectColumns, horizontal, vertical,
    Fin.rev_castSucc, Fin.rev_succ]

theorem occupy_reflectRows {N : ℕ} (E : Edges N) (row col : Fin N) :
    (E.reflectRows).occupation row col =
      (E.occupation row.rev col).reflectRows := by
  simp [occupation, reflectRows, Occupation.reflectRows, horizontal, vertical,
    Fin.rev_castSucc, Fin.rev_succ]

theorem occupy_reflectAntiDiagonal {N : ℕ} (E : Edges N) (row col : Fin N) :
    (E.reflectAntiDiagonal).occupation row col =
      (E.occupation col.rev row.rev).reflectAntiDiagonal := by
  simp [occupation, reflectAntiDiagonal, Occupation.reflectAntiDiagonal, horizontal, vertical,
    Fin.rev_castSucc, Fin.rev_succ]

theorem DomainWall.reflectColumns {N : ℕ} {E : Edges N} (h : E.DomainWall) :
    E.reflectColumns.DomainWall := by
  constructor
  · intro row col
    rw [occupy_reflectColumns]
    exact Occupation.reflectColumns_ice _ (h.ice row col.rev)
  · intro row
    simp [Edges.reflectColumns, horizontal, vertical, h.east]
  · intro col
    simp [Edges.reflectColumns, horizontal, vertical, h.south]
  · intro row
    simp [Edges.reflectColumns, horizontal, vertical, h.west]
  · intro col
    simp [Edges.reflectColumns, horizontal, vertical, h.north]

theorem DomainWall.reflectRows {N : ℕ} {E : Edges N} (h : E.DomainWall) :
    E.reflectRows.DomainWall := by
  constructor
  · intro row col
    rw [occupy_reflectRows]
    exact Occupation.reflectRows_ice _ (h.ice row.rev col)
  · intro row
    simp [Edges.reflectRows, horizontal, vertical, h.west]
  · intro col
    simp [Edges.reflectRows, horizontal, vertical, h.north]
  · intro row
    simp [Edges.reflectRows, horizontal, vertical, h.east]
  · intro col
    simp [Edges.reflectRows, horizontal, vertical, h.south]

theorem DomainWall.reflectAntiDiagonal {N : ℕ} {E : Edges N} (h : E.DomainWall) :
    E.reflectAntiDiagonal.DomainWall := by
  constructor
  · intro row col
    rw [occupy_reflectAntiDiagonal]
    exact Occupation.reflectAntiDiagonal_ice _ (h.ice col.rev row.rev)
  · intro row
    simp [Edges.reflectAntiDiagonal, horizontal, vertical, h.north]
  · intro col
    simp [Edges.reflectAntiDiagonal, horizontal, vertical, h.east]
  · intro row
    simp [Edges.reflectAntiDiagonal, horizontal, vertical, h.south]
  · intro col
    simp [Edges.reflectAntiDiagonal, horizontal, vertical, h.west]

theorem reflectColumns_involutive (N : ℕ) :
    Function.Involutive (reflectColumns : Edges N → Edges N) := by
  intro E
  apply Prod.ext
  · funext row cut
    simp [reflectColumns, horizontal]
  · funext cut col
    simp [reflectColumns, vertical]

theorem reflectRows_involutive (N : ℕ) :
    Function.Involutive (reflectRows : Edges N → Edges N) := by
  intro E
  apply Prod.ext
  · funext row cut
    simp [reflectRows, horizontal]
  · funext cut col
    simp [reflectRows, vertical]

theorem reflectAntiDiagonal_involutive (N : ℕ) :
    Function.Involutive (reflectAntiDiagonal : Edges N → Edges N) := by
  intro E
  apply Prod.ext
  · funext row cut
    simp [reflectAntiDiagonal, horizontal, vertical]
  · funext cut col
    simp [reflectAntiDiagonal, horizontal, vertical]

end Edges

namespace Configuration

/-- Reflection from the south-east corner to the south-west corner. -/
def reflectColumns (N : ℕ) : Configuration N ≃ Configuration N :=
  Function.Involutive.toPerm
    (fun σ => ⟨σ.val.reflectColumns, σ.property.reflectColumns⟩)
    (fun σ => Subtype.ext (Edges.reflectColumns_involutive N σ.val))

/-- Reflection from the south-east corner to the north-east corner. -/
def reflectRows (N : ℕ) : Configuration N ≃ Configuration N :=
  Function.Involutive.toPerm
    (fun σ => ⟨σ.val.reflectRows, σ.property.reflectRows⟩)
    (fun σ => Subtype.ext (Edges.reflectRows_involutive N σ.val))

/-- Reflection from the south-east corner to the north-west corner. -/
def reflectBoth (N : ℕ) : Configuration N ≃ Configuration N :=
  (reflectRows N).trans (reflectColumns N)

/-- The anti-diagonal reflection with arrow reversal. -/
def reflectAntiDiagonal (N : ℕ) : Configuration N ≃ Configuration N :=
  Function.Involutive.toPerm
    (fun σ => ⟨σ.val.reflectAntiDiagonal, σ.property.reflectAntiDiagonal⟩)
    (fun σ => Subtype.ext (Edges.reflectAntiDiagonal_involutive N σ.val))

private def reverseFin (N : ℕ) : Fin N ≃ Fin N :=
  Function.Involutive.toPerm Fin.rev Fin.rev_rev

theorem weight_reflectColumns {N : ℕ} (W : Weights) (σ : Configuration N) :
    weight W.swap (reflectColumns N σ) = weight W σ := by
  unfold weight
  apply Fintype.prod_equiv (Equiv.prodCongr (Equiv.refl (Fin N)) (reverseFin N))
  intro u
  change (((σ.val).reflectColumns).occupation u.1 u.2).weight W.swap =
    (σ.val.occupation u.1 u.2.rev).weight W
  rw [Edges.occupy_reflectColumns]
  exact Occupation.reflectColumns_weight _ (σ.property.ice u.1 u.2.rev) W

theorem weight_reflectRows {N : ℕ} (W : Weights) (σ : Configuration N) :
    weight W.swap (reflectRows N σ) = weight W σ := by
  unfold weight
  apply Fintype.prod_equiv (Equiv.prodCongr (reverseFin N) (Equiv.refl (Fin N)))
  intro u
  change (((σ.val).reflectRows).occupation u.1 u.2).weight W.swap =
    (σ.val.occupation u.1.rev u.2).weight W
  rw [Edges.occupy_reflectRows]
  exact Occupation.reflectRows_weight _ (σ.property.ice u.1.rev u.2) W

theorem weight_reflectBoth {N : ℕ} (W : Weights) (σ : Configuration N) :
    weight W (reflectBoth N σ) = weight W σ := by
  change weight W.swap.swap (reflectColumns N (reflectRows N σ)) = weight W σ
  rw [weight_reflectColumns, weight_reflectRows]

theorem weight_reflectAntiDiagonal {N : ℕ} (W : Weights) (σ : Configuration N) :
    weight W (reflectAntiDiagonal N σ) = weight W σ := by
  unfold weight
  apply Fintype.prod_equiv
    ((Equiv.prodComm (Fin N) (Fin N)).trans (Equiv.prodCongr (reverseFin N) (reverseFin N)))
  intro u
  change (((σ.val).reflectAntiDiagonal).occupation u.1 u.2).weight W =
    (σ.val.occupation u.2.rev u.1.rev).weight W
  rw [Edges.occupy_reflectAntiDiagonal]
  exact Occupation.reflectAntiDiagonal_weight _ (σ.property.ice u.2.rev u.1.rev) W

private theorem probability_reflection {N : ℕ} (e : Configuration N ≃ Configuration N)
    (W W' : Weights) (h : ∀ σ, weight W' (e σ) = weight W σ) (σ : Configuration N) :
    probability W' (e σ) = probability W σ := by
  have hp : partition N W = partition N W' :=
    Fintype.sum_equiv e _ _ fun τ => (h τ).symm
  simp only [probability, h, ← hp]

theorem probability_reflectColumns {N : ℕ} (W : Weights) (σ : Configuration N) :
    probability W.swap (reflectColumns N σ) = probability W σ :=
  probability_reflection _ _ _ (weight_reflectColumns W) σ

theorem probability_reflectRows {N : ℕ} (W : Weights) (σ : Configuration N) :
    probability W.swap (reflectRows N σ) = probability W σ :=
  probability_reflection _ _ _ (weight_reflectRows W) σ

theorem probability_reflectBoth {N : ℕ} (W : Weights) (σ : Configuration N) :
    probability W (reflectBoth N σ) = probability W σ :=
  probability_reflection _ _ _ (weight_reflectBoth W) σ

theorem probability_reflectAntiDiagonal {N : ℕ} (W : Weights) (σ : Configuration N) :
    probability W (reflectAntiDiagonal N σ) = probability W σ :=
  probability_reflection _ _ _ (weight_reflectAntiDiagonal W) σ

end Configuration

/-- The single-path row weight (2.1) after dividing the vertex weights by a. -/
noncomputable def rowWeight (W : Weights) : ℕ → ℝ
  | 0 => W.straightRatio
  | d + 1 => W.turnRatio ^ 2 * W.straightRatio ^ d

@[simp] theorem rowWeight_zero (W : Weights) : rowWeight W 0 = W.straightRatio := rfl

@[simp] theorem rowWeight_succ (W : Weights) (d : ℕ) :
    rowWeight W (d + 1) = W.turnRatio ^ 2 * W.straightRatio ^ d := rfl

/-- The row weight formed by the actual list of normalized local states. -/
theorem rowWeight_vertex_product (W : Weights) (d : ℕ) :
    rowWeight W d =
      ((if d = 0 then [Vertex.vertical] else
          [.southToEast] ++ List.replicate (d - 1) .horizontal ++ [.westToNorth]).map
        (fun v => v.weight W / W.a)).prod := by
  cases d with
  | zero => simp [Weights.straightRatio]
  | succ d =>
    simp [Weights.straightRatio, Weights.turnRatio, List.map_replicate, List.prod_replicate]
    ring

/-- Equation (2.2) describes the replacement of the two normalized turn
weights by the normalized weight of the full vertex. -/
theorem contact_weight (W : Weights) :
    (Vertex.westToNorth.weight W / W.a) * (Vertex.southToEast.weight W / W.a) *
      W.contactFactor = Vertex.full.weight W / W.a := by
  simp only [Vertex.weight_westToNorth, Vertex.weight_southToEast, Vertex.weight_full]
  rw [← pow_two, div_self (ne_of_gt W.a_pos)]
  exact W.normalized_contact

noncomputable def rowKernel (W : Weights) (d : ℤ) : ℝ :=
  if 0 ≤ d then rowWeight W d.toNat else 0

noncomputable def contactKernel (W : Weights) (d : ℤ) : ℝ :=
  if d < 0 then 0 else if d = 0 then W.contactFactor else 1

def AdjacentLogConcave (f : ℤ → ℝ) : Prop :=
  ∀ d, f (d - 1) * f (d + 1) ≤ f d ^ 2

private theorem rowWeight_one_logConcave_iff (W : Weights) :
    rowWeight W 0 * rowWeight W 2 ≤ rowWeight W 1 ^ 2 ↔ W.b ≤ W.c := by
  simp only [rowWeight_zero, rowWeight_succ, pow_zero, pow_one, mul_one]
  have hratio : W.straightRatio ≤ W.turnRatio ↔ W.b ≤ W.c :=
    div_le_div_iff_of_pos_right W.a_pos
  rw [← hratio]
  change W.straightRatio * (W.turnRatio ^ 2 * W.straightRatio) ≤
      (W.turnRatio ^ 2) ^ 2 ↔ W.straightRatio ≤ W.turnRatio
  have hc := W.turnRatio_pos
  have hb := W.straightRatio_pos
  have hc2 : 0 < W.turnRatio ^ 2 := pow_pos hc _
  have hfactor :
      W.straightRatio * (W.turnRatio ^ 2 * W.straightRatio) =
        W.turnRatio ^ 2 * W.straightRatio ^ 2 := by ring
  rw [hfactor, pow_two (W.turnRatio ^ 2), mul_le_mul_iff_right₀ hc2]
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_pos (sub_pos.mpr h') (add_pos hb hc)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (le_of_lt (add_pos hc hb))]

theorem rowKernel_logConcave_iff (W : Weights) :
    AdjacentLogConcave (rowKernel W) ↔ W.b ≤ W.c := by
  constructor
  · intro h
    apply (rowWeight_one_logConcave_iff W).mp
    simpa [rowKernel] using h 1
  · intro h d
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · have hprev : d - 1 < 0 := by omega
      simp only [rowKernel, if_neg (not_le.mpr hd), if_neg (not_le.mpr hprev),
        zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), le_rfl]
    · simpa [rowKernel] using sq_nonneg (rowWeight W 0)
    · have hprev : 0 ≤ d - 1 := by omega
      have hnext : 0 ≤ d + 1 := by omega
      simp only [rowKernel, if_pos hd.le, if_pos hprev, if_pos hnext]
      by_cases h_one : d = 1
      · subst d
        exact (rowWeight_one_logConcave_iff W).mpr h
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, d = (n : ℤ) + 2 :=
          ⟨(d - 2).toNat, by omega⟩
        have hcenterNat : d.toNat = n + 2 := by omega
        have hprevNat : (d - 1).toNat = n + 1 := by omega
        have hnextNat : (d + 1).toNat = n + 3 := by omega
        rw [hcenterNat, hprevNat, hnextNat]
        simp only [rowWeight_succ, pow_succ]
        ring_nf
        exact le_rfl

theorem contactFactor_le_one_iff (W : Weights) : W.contactFactor ≤ 1 ↔ W.a ≤ W.c := by
  have hp := div_pos W.a_pos W.c_pos
  have hdiv : W.a / W.c ≤ 1 ↔ W.a ≤ W.c := by
    rw [div_le_iff₀ W.c_pos, one_mul]
  rw [← hdiv]
  constructor
  · intro h
    by_contra! h'
    unfold Weights.contactFactor at h
    nlinarith [mul_pos (sub_pos.mpr h') (by positivity : 0 < W.a / W.c + 1)]
  · intro h
    unfold Weights.contactFactor
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 1 + W.a / W.c)]

theorem contactKernel_logConcave_iff (W : Weights) :
    AdjacentLogConcave (contactKernel W) ↔ W.a ≤ W.c := by
  constructor
  · intro h
    apply (contactFactor_le_one_iff W).mp
    simpa [contactKernel] using h 1
  · intro h d
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · have hprev : d - 1 < 0 := by omega
      simp [contactKernel, hd, hprev]
    · simpa [contactKernel] using sq_nonneg W.contactFactor
    · by_cases h_one : d = 1
      · subst d
        simpa [contactKernel] using (contactFactor_le_one_iff W).mpr h
      · have hprev : 0 < d - 1 := by omega
        have hnext : 0 < d + 1 := by omega
        simp [contactKernel, not_lt.mpr hd.le, not_lt.mpr hprev.le,
          not_lt.mpr hnext.le, ne_of_gt hd, ne_of_gt hprev, ne_of_gt hnext]

theorem row_and_contact_logConcave_iff (W : Weights) :
    AdjacentLogConcave (rowKernel W) ∧ AdjacentLogConcave (contactKernel W) ↔
      W.admissible := by
  rw [rowKernel_logConcave_iff, contactKernel_logConcave_iff, Weights.admissible, and_comm]

/-- The normalising constant inside the logarithm in (1.3). -/
def stepNormalizer (W : Weights) (lam : ℝ) : ℝ :=
  1 + (W.c / W.b) ^ 2 / (Real.exp lam - 1)

def rowFreeEnergy (W : Weights) (lam : ℝ) : ℝ :=
  Real.log (stepNormalizer W lam)

theorem stepNormalizer_gt_one (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    1 < stepNormalizer W lam := by
  have hden : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)
  have hterm : 0 < (W.c / W.b) ^ 2 / (Real.exp lam - 1) :=
    div_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hden
  unfold stepNormalizer
  linarith

theorem stepNormalizer_pos (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    0 < stepNormalizer W lam := lt_trans zero_lt_one (stepNormalizer_gt_one W hlam)

theorem rowFreeEnergy_pos (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    0 < rowFreeEnergy W lam :=
  Real.log_pos (stepNormalizer_gt_one W hlam)

theorem rowFreeEnergy_strictAntiOn (W : Weights) :
    StrictAntiOn (rowFreeEnergy W) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hden : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx')
  have hstep : Real.exp x - 1 < Real.exp y - 1 :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr hxy) 1
  have hfrac := div_lt_div_of_pos_left (pow_pos (div_pos W.c_pos W.b_pos) 2) hden hstep
  exact Real.log_lt_log (stepNormalizer_pos W hy) (add_lt_add_right hfrac 1)

theorem rowFreeEnergy_relation (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    (Real.exp lam - 1) * (Real.exp (rowFreeEnergy W lam) - 1) = (W.c / W.b) ^ 2 := by
  have hd : Real.exp lam - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam))
  rw [rowFreeEnergy, Real.exp_log (stepNormalizer_pos W hlam), stepNormalizer]
  field_simp [hd]
  ring

theorem rowFreeEnergy_involution (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    rowFreeEnergy W (rowFreeEnergy W lam) = lam := by
  have hΛ := rowFreeEnergy_pos W hlam
  have hn : Real.exp (rowFreeEnergy W lam) - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hΛ))
  have heq : (Real.exp (rowFreeEnergy W lam) - 1) *
      (Real.exp (rowFreeEnergy W (rowFreeEnergy W lam)) - 1) =
      (Real.exp (rowFreeEnergy W lam) - 1) * (Real.exp lam - 1) := by
    rw [rowFreeEnergy_relation W hΛ, mul_comm, rowFreeEnergy_relation W hlam]
  apply Real.exp_injective
  linarith [mul_left_cancel₀ hn heq]

private def stepUnnormalized (W : Weights) (lam : ℝ) (d : ℕ) : ℝ :=
  (if d = 0 then 1 else (W.c / W.b) ^ 2) * Real.exp (-lam * (d : ℝ))

/-- The free walk mass in (2.3). -/
def stepMass (W : Weights) (lam : ℝ) (d : ℕ) : ℝ :=
  stepUnnormalized W lam d / stepNormalizer W lam

theorem stepMass_pos (W : Weights) {lam : ℝ} (hlam : 0 < lam) (d : ℕ) :
    0 < stepMass W lam d := by
  unfold stepMass stepUnnormalized
  apply div_pos _ (stepNormalizer_pos W hlam)
  apply mul_pos _ (Real.exp_pos _)
  split_ifs
  · exact zero_lt_one
  · exact pow_pos (div_pos W.c_pos W.b_pos) _

private theorem hasSum_stepUnnormalized (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun d : ℕ => stepUnnormalized W lam d) (stepNormalizer W lam) := by
  let q := Real.exp (-lam)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have htail :
      HasSum (fun n : ℕ => stepUnnormalized W lam (n + 1))
        ((W.c / W.b) ^ 2 / (Real.exp lam - 1)) := by
    convert (hasSum_geometric_of_lt_one hq0.le hq1).mul_left
      ((W.c / W.b) ^ 2 * q) using 1
    · funext n
      have h : -lam * ((n + 1 : ℕ) : ℝ) = (n : ℝ) * -lam + -lam := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [stepUnnormalized, if_neg (Nat.succ_ne_zero n), h, Real.exp_add, Real.exp_nat_mul]
      change (W.c / W.b) ^ 2 * (q ^ n * q) = (W.c / W.b) ^ 2 * q * q ^ n
      ring
    · have hd : Real.exp lam - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam))
      change (W.c / W.b) ^ 2 / (Real.exp lam - 1) =
        (W.c / W.b) ^ 2 * Real.exp (-lam) * (1 - Real.exp (-lam))⁻¹
      rw [Real.exp_neg]
      have he : 1 - (Real.exp lam)⁻¹ = (Real.exp lam - 1) / Real.exp lam := by
        field_simp [Real.exp_ne_zero lam]
      rw [he]
      field_simp [hd, Real.exp_ne_zero lam]
  have hzero : stepUnnormalized W lam 0 = 1 := by simp [stepUnnormalized]
  simpa only [Finset.sum_range_one, hzero, stepNormalizer, add_comm] using
    (hasSum_nat_add_iff 1).mp htail

theorem hasSum_stepMass (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun d : ℕ => stepMass W lam d) 1 := by
  simpa [stepMass, div_eq_mul_inv, ne_of_gt (stepNormalizer_pos W hlam)] using
    (hasSum_stepUnnormalized W hlam).mul_right (stepNormalizer W lam)⁻¹

theorem stepMass_zero (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    stepMass W lam 0 = Real.exp (-rowFreeEnergy W lam) := by
  simp [stepMass, stepUnnormalized, rowFreeEnergy, Real.exp_neg,
    Real.exp_log (stepNormalizer_pos W hlam), one_div]

/-- The geometric survival probability used for the exit step in (2.27).
The sum runs over increments strictly greater than `m`. -/
theorem hasSum_stepMass_tail (W : Weights) {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    HasSum (fun j : ℕ => stepMass W lam (j + m + 1))
      ((1 - Real.exp (-rowFreeEnergy W lam)) * Real.exp (-lam * (m : ℝ))) := by
  have htail := (hasSum_nat_add_iff' 1).mpr (hasSum_stepMass W hlam)
  have htail' : HasSum (fun j : ℕ => stepMass W lam (j + 1))
      (1 - Real.exp (-rowFreeEnergy W lam)) := by
    simpa [stepMass_zero W hlam] using htail
  refine ((htail'.mul_right (Real.exp (-lam * (m : ℝ)))).congr_fun ?_)
  intro j
  have he : -lam * ((j + m + 1 : ℕ) : ℝ) =
      -lam * ((j + 1 : ℕ) : ℝ) + -lam * (m : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  unfold stepMass stepUnnormalized
  rw [if_neg (by omega : j + m + 1 ≠ 0), if_neg (Nat.succ_ne_zero j),
    he, Real.exp_add]
  ring

/-- The closed first-moment formula for the free step distribution. -/
def stepMean (W : Weights) (lam : ℝ) : ℝ :=
  ((W.c / W.b) ^ 2 * Real.exp lam) /
    ((Real.exp lam - 1) * (Real.exp lam - 1 + (W.c / W.b) ^ 2))

theorem hasSum_stepMean (W : Weights) {lam : ℝ} (hlam : 0 < lam) :
    HasSum (fun d : ℕ => (d : ℝ) * stepMass W lam d) (stepMean W lam) := by
  let decay := Real.exp (-lam)
  let multiplier := (W.c / W.b) ^ 2 / stepNormalizer W lam
  have hnorm : ‖decay‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-lam))]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left multiplier
  have hf : (fun d : ℕ => (d : ℝ) * stepMass W lam d) =
      (fun d : ℕ => multiplier * ((d : ℝ) * decay ^ d)) := by
    funext d
    cases d with
    | zero => simp
    | succ d =>
      rw [stepMass, stepUnnormalized, if_neg (Nat.succ_ne_zero d),
        show -lam * ((d + 1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) * -lam by ring,
        Real.exp_nat_mul]
      dsimp only [multiplier, decay]
      ring
  have hd : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)
  have hadd : 0 < Real.exp lam - 1 + (W.c / W.b) ^ 2 := add_pos_of_pos_of_nonneg hd (sq_nonneg _)
  have hZ :
      stepNormalizer W lam = (Real.exp lam - 1 + (W.c / W.b) ^ 2) / (Real.exp lam - 1) := by
    unfold stepNormalizer
    field_simp [ne_of_gt hd]
  have hdecay : 1 - decay = (Real.exp lam - 1) / Real.exp lam := by
    dsimp only [decay]
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero lam]
  have hc : multiplier * (decay / (1 - decay) ^ 2) = stepMean W lam := by
    rw [hdecay]
    unfold multiplier stepMean
    rw [hZ]
    dsimp only [decay]
    rw [Real.exp_neg]
    field_simp [ne_of_gt hd, ne_of_gt hadd, Real.exp_ne_zero lam]
  rw [hf, ← hc]
  exact h

theorem rowWeight_eq_stepMass (W : Weights) {lam : ℝ} (hlam : 0 < lam) (d : ℕ) :
    rowWeight W d = W.straightRatio * Real.exp (rowFreeEnergy W lam) *
      (W.straightRatio * Real.exp lam) ^ d * stepMass W lam d := by
  have hZ := stepNormalizer_pos W hlam
  rw [rowFreeEnergy, Real.exp_log hZ]
  cases d with
  | zero =>
    simp [stepMass, stepUnnormalized, ne_of_gt hZ]
  | succ d =>
    have hratio : W.straightRatio ^ 2 * (W.c / W.b) ^ 2 = W.turnRatio ^ 2 := by
      unfold Weights.straightRatio Weights.turnRatio
      field_simp [ne_of_gt W.a_pos, ne_of_gt W.b_pos]
    have hexp : Real.exp (((d + 1 : ℕ) : ℝ) * lam) *
        Real.exp (-lam * ((d + 1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.exp_add, show ((d + 1 : ℕ) : ℝ) * lam + -lam * ((d + 1 : ℕ) : ℝ) = 0 by ring,
        Real.exp_zero]
    symm
    simp only [mul_pow, ← Real.exp_nat_mul, rowWeight_succ, stepMass,
      stepUnnormalized, Nat.succ_ne_zero, if_false]
    rw [pow_succ W.straightRatio d]
    calc
      _ = (W.straightRatio ^ 2 * (W.c / W.b) ^ 2) * W.straightRatio ^ d *
          (Real.exp (((d + 1 : ℕ) : ℝ) * lam) * Real.exp (-lam * ((d + 1 : ℕ) : ℝ))) := by
        field_simp [ne_of_gt hZ]
      _ = _ := by rw [hexp, mul_one, hratio]

def stepLogTransform (W : Weights) (lam k : ℝ) : ℝ :=
  rowFreeEnergy W (lam + k) - rowFreeEnergy W lam

private theorem stepUnnormalized_tilt (W : Weights) (lam k : ℝ) (d : ℕ) :
    stepUnnormalized W (lam + k) d =
      Real.exp (-k * (d : ℝ)) * stepUnnormalized W lam d := by
  have hexp : Real.exp (-(lam + k) * (d : ℝ)) =
      Real.exp (-k * (d : ℝ)) * Real.exp (-lam * (d : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [stepUnnormalized, hexp]
  ring

/-- The pointwise exponential-family identity in (2.4). -/
theorem stepMass_exponentialFamily (W : Weights) {lam k : ℝ}
    (hlam : 0 < lam) (hlamk : 0 < lam + k) (d : ℕ) :
    stepMass W (lam + k) d =
      Real.exp (-k * (d : ℝ) - stepLogTransform W lam k) * stepMass W lam d := by
  have hZ := stepNormalizer_pos W hlam
  have hZ' := stepNormalizer_pos W hlamk
  simp only [stepMass, stepUnnormalized_tilt W lam k d, stepLogTransform, Real.exp_sub,
    rowFreeEnergy, Real.exp_log hZ, Real.exp_log hZ']
  field_simp [ne_of_gt hZ, ne_of_gt hZ']

/-- The free walk Laplace transform in (2.4). -/
theorem hasSum_stepMass_laplace (W : Weights) {lam k : ℝ}
    (hlam : 0 < lam) (hlamk : 0 < lam + k) :
    HasSum (fun d : ℕ => Real.exp (-k * (d : ℝ)) * stepMass W lam d)
      (Real.exp (stepLogTransform W lam k)) := by
  have h := (hasSum_stepMass W hlamk).mul_left (Real.exp (stepLogTransform W lam k))
  rw [mul_one] at h
  convert h using 1
  funext d
  rw [stepMass_exponentialFamily W hlam hlamk d, ← mul_assoc, ← Real.exp_add,
    show stepLogTransform W lam k + (-k * (d : ℝ) - stepLogTransform W lam k) =
      -k * (d : ℝ) by ring]

/-- The two tilt factors in the product of row weights depend only on the
number of rows and the prescribed endpoints of a nondecreasing path. -/
theorem rowWeight_bridge_product (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → ℕ) (hx : Monotone x) (n : ℕ) :
    (∏ i ∈ Finset.range n, rowWeight W (x (i + 1) - x i)) =
      (W.straightRatio * Real.exp (rowFreeEnergy W lam)) ^ n *
      (W.straightRatio * Real.exp lam) ^ (x n - x 0) *
      ∏ i ∈ Finset.range n, stepMass W lam (x (i + 1) - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, rowWeight_eq_stepMass W hlam]
    have hx₀ : x 0 ≤ x n := hx (Nat.zero_le n)
    have hx₁ : x n ≤ x (n + 1) := hx (Nat.le_succ n)
    have h : x (n + 1) - x 0 = (x n - x 0) + (x (n + 1) - x n) := by omega
    rw [h,
      pow_add (W.straightRatio * Real.exp lam) (x n - x 0) (x (n + 1) - x n),
      pow_succ (W.straightRatio * Real.exp (rowFreeEnergy W lam)) n]
    ring

end

end SixVertexJams
