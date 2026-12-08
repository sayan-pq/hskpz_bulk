import SixVertexJams.Spectral
import SixVertexJams.ProbeGeometry
import Mathlib.Order.Interval.Finset.Fin

/-!
# The bottom-row partition-function transform

The domain-wall conditions force the first row to consist of horizontal
vertices, a single west-to-north turn, and empty vertices. Changing the
weights in this row therefore gives the boundary moment-generating function
identity (2.21).
-/

namespace SixVertexJams.BoundaryTransform

open scoped BigOperators
open Set

noncomputable section

/-- The bottom turn's column, in the paper's one-based coordinates. -/
def bottomExit {n : ℕ} (σ : Configuration (n + 1)) : ℕ :=
  (Probe.outerColumn σ 0).val + 1

theorem bottomExit_eq_exitPosition {n : ℕ} (σ : Configuration (n + 1)) :
    (bottomExit σ : ℤ) = Probe.exitPosition σ 0 := by
  simp [bottomExit, Probe.exitPosition]

theorem bottomExit_bounds {n : ℕ} (σ : Configuration (n + 1)) :
    1 ≤ bottomExit σ ∧ bottomExit σ ≤ n + 1 := by
  have h := (Probe.outerColumn σ 0).isLt
  unfold bottomExit
  omega

private theorem bottom_exitColumns {n : ℕ} (σ : Configuration (n + 1)) :
    Probe.exitColumns σ 0 = {Probe.outerColumn σ 0} := by
  have hcard : (Probe.exitColumns σ (0 : Fin (n + 1))).card = 1 :=
    σ.pathRows.rowCard (0 : Fin (n + 1)).succ
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hout : Probe.outerColumn σ 0 ∈ Probe.exitColumns σ 0 := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Probe.north_outerColumn σ 0⟩
  rw [hc, Finset.mem_singleton] at hout
  rw [hc, hout]

private theorem bottom_south_false {n : ℕ} (σ : Configuration (n + 1)) (c : Fin (n + 1)) :
    σ.val.vertical (0 : Fin (n + 1)).castSucc c = false :=
  σ.prop.south c

private theorem bottom_north_false {n : ℕ} (σ : Configuration (n + 1)) {c : Fin (n + 1)}
    (hc : c ≠ Probe.outerColumn σ 0) :
    σ.val.vertical (0 : Fin (n + 1)).succ c = false := by
  cases he : σ.val.vertical (0 : Fin (n + 1)).succ c
  · rfl
  · have hm : c ∈ Probe.exitColumns σ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    rw [bottom_exitColumns, Finset.mem_singleton] at hm
    exact (hc hm).elim

private theorem bottom_west_true {n : ℕ} (σ : Configuration (n + 1)) {c : Fin (n + 1)}
    (hc : c ≤ Probe.outerColumn σ 0) :
    σ.val.horizontal 0 c.castSucc = true :=
  Probe.west_true_before_outerColumn σ 0 0 (fun x _ => bottom_south_false σ x) c
    (Nat.zero_le _) hc

theorem occupation_bottom_left {n : ℕ} (σ : Configuration (n + 1)) {c : Fin (n + 1)}
    (hc : c < Probe.outerColumn σ 0) :
    σ.val.occupation 0 c = Vertex.horizontal.occupation := by
  let next : Fin (n + 1) := ⟨c.val + 1, (Nat.succ_le_of_lt hc).trans_lt (Probe.outerColumn σ 0).isLt⟩
  have hnext : next ≤ Probe.outerColumn σ 0 := Nat.succ_le_of_lt hc
  have hcut : next.castSucc = c.succ := Fin.ext rfl
  have he := bottom_west_true σ hnext
  rw [hcut] at he
  simp only [Edges.occupation, Vertex.occupation, bottom_west_true σ hc.le,
    bottom_south_false σ c, bottom_north_false σ hc.ne, he]

theorem occupation_bottom_turn {n : ℕ} (σ : Configuration (n + 1)) :
    σ.val.occupation 0 (Probe.outerColumn σ 0) = Vertex.westToNorth.occupation := by
  let c := Probe.outerColumn σ 0
  have he : σ.val.horizontal 0 c.succ = false :=
    Probe.horizontal_false_right_of_outerColumn σ 0 c.succ (Nat.lt_succ_self c.val)
  change σ.val.occupation 0 c = Vertex.westToNorth.occupation
  simp only [Edges.occupation, Vertex.occupation, bottom_west_true σ (c := c) le_rfl,
    bottom_south_false σ c, he, show σ.val.vertical (0 : Fin (n + 1)).succ c = true from
      Probe.north_outerColumn σ 0]

theorem occupation_bottom_right {n : ℕ} (σ : Configuration (n + 1)) {c : Fin (n + 1)}
    (hc : Probe.outerColumn σ 0 < c) :
    σ.val.occupation 0 c = Vertex.empty.occupation :=
  Probe.occupation_empty_right_of_outerColumn σ 0 c hc

/-- The product of the vertex weights in one row. -/
def rowProduct {N : ℕ} (W : Weights) (σ : Configuration N) (r : Fin N) : ℝ :=
  ∏ c : Fin N, (σ.val.occupation r c).weight W

theorem bottom_rowProduct {n : ℕ} (W : Weights) (σ : Configuration (n + 1)) :
    rowProduct W σ 0 = W.b ^ (bottomExit σ - 1) * W.c * W.a ^ ((n + 1) - bottomExit σ) := by
  let j := Probe.outerColumn σ 0
  have hFactor (c : Fin (n + 1)) :
      (σ.val.occupation 0 c).weight W =
        (if c < j then W.b else 1) * (if c = j then W.c else 1) * (if j < c then W.a else 1) := by
    rcases lt_trichotomy c j with hlt | rfl | hgt
    · rw [occupation_bottom_left σ hlt]
      simp [Occupation.weight, Vertex.occupation, hlt, hlt.ne, not_lt_of_gt hlt]
    · rw [occupation_bottom_turn]
      simp [Occupation.weight, Vertex.occupation]
    · rw [occupation_bottom_right σ hgt]
      simp [Occupation.weight, Vertex.occupation, hgt, hgt.ne', not_lt_of_gt hgt]
  unfold rowProduct
  simp_rw [hFactor, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ j)]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hLeft : (Finset.univ.filter fun c : Fin (n + 1) => c < j) = Finset.Iio j := by
    ext c
    simp
  have hRight : (Finset.univ.filter fun c : Fin (n + 1) => j < c) = Finset.Ioi j := by
    ext c
    simp
  rw [hLeft, hRight, Finset.prod_const, Finset.prod_const, Fin.card_Iio, Fin.card_Ioi]
  have hRightCount : n + 1 - 1 - (j : ℕ) = (n + 1) - bottomExit σ := by
    dsimp [bottomExit, j]
    omega
  rw [hRightCount]
  simp [bottomExit, j]

/-- The local weights after shifting a row in the positive spectral strip. -/
def shiftedWeights (P : Spectral.Parameters) (ξ : ℝ)
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) : Weights :=
  ⟨P.aAt ξ, P.bAt ξ, P.c, P.aAt_pos hξ, P.bAt_pos hξ, P.c_pos⟩

/-- The weight of the configuration with a shift in the bottom row. -/
def bottomShiftWeight (P : Spectral.Parameters) (ξ : ℝ)
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    {n : ℕ} (σ : Configuration (n + 1)) : ℝ :=
  ∏ r : Fin (n + 1), rowProduct (if r = 0 then shiftedWeights P ξ hξ else P.weights) σ r

private theorem shifted_bottom_rowProduct_factor (P : Spectral.Parameters) (ξ : ℝ)
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    {n : ℕ} (σ : Configuration (n + 1)) :
    rowProduct (shiftedWeights P ξ hξ) σ 0 =
      ((P.b / P.bAt ξ) * (P.aAt ξ / P.a) ^ (n + 1) * Real.exp (P.tilt ξ * bottomExit σ)) *
        rowProduct P.weights σ 0 := by
  have hb := bottomExit_bounds σ
  rw [← P.row_shift_factor hξ hb.1 hb.2, bottom_rowProduct, bottom_rowProduct]
  change P.bAt ξ ^ (bottomExit σ - 1) * P.c * P.aAt ξ ^ ((n + 1) - bottomExit σ) =
    ((P.bAt ξ / P.b) ^ (bottomExit σ - 1) * (P.aAt ξ / P.a) ^ ((n + 1) - bottomExit σ)) *
    (P.b ^ (bottomExit σ - 1) * P.c * P.a ^ ((n + 1) - bottomExit σ))
  simp only [div_pow]
  field_simp [P.a_pos.ne', P.b_pos.ne']

theorem bottomShiftWeight_factor (P : Spectral.Parameters) (ξ : ℝ)
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    {n : ℕ} (σ : Configuration (n + 1)) :
    bottomShiftWeight P ξ hξ σ =
      ((P.b / P.bAt ξ) * (P.aAt ξ / P.a) ^ (n + 1) * Real.exp (P.tilt ξ * bottomExit σ)) *
        Configuration.weight P.weights σ := by
  unfold bottomShiftWeight Configuration.weight
  rw [Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false]
  rw [shifted_bottom_rowProduct_factor]
  simp only [rowProduct, mul_assoc]

/-- The partition function when the bottom row carries the sole nonzero shift. -/
def bottomShiftPartition (P : Spectral.Parameters) (n : ℕ) (ξ : ℝ)
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) : ℝ :=
  ∑ σ : Configuration (n + 1), bottomShiftWeight P ξ hξ σ

/-- The finite-size moment-generating function (h_N) of the boundary turn. -/
def boundaryMoment (W : Weights) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ σ : Configuration (n + 1),
    Configuration.probability W σ * Real.exp (u * bottomExit σ)

/-- Equation (2.21), for (N=n+1) and a shift in the positive spectral strip. -/
theorem bottomShiftPartition_eq_boundaryMoment (P : Spectral.Parameters) (n : ℕ)
    (ξ : ℝ) (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    bottomShiftPartition P n ξ hξ / Configuration.partition (n + 1) P.weights =
      (P.b / P.bAt ξ) * (P.aAt ξ / P.a) ^ (n + 1) * boundaryMoment P.weights n (P.tilt ξ) := by
  unfold bottomShiftPartition boundaryMoment
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [bottomShiftWeight_factor, Configuration.probability]
  ring

end

theorem bottom_horizontal_iff {n : ℕ} (σ : Configuration (n + 1)) (cut : Fin (n + 2)) :
    σ.val.horizontal 0 cut = true ↔ cut.val + 1 ≤ bottomExit σ := by
  cases cut using Fin.lastCases with
  | last =>
    rw [σ.prop.east 0]
    have hb := (bottomExit_bounds σ).2
    change (false = true) ↔ n + 1 + 1 ≤ bottomExit σ
    exact iff_of_false (by decide) (by omega)
  | cast c =>
    by_cases hc : c ≤ Probe.outerColumn σ 0
    · rw [bottom_west_true σ hc]
      exact iff_of_true rfl (Nat.succ_le_succ hc)
    · have hlt : Probe.outerColumn σ 0 < c := lt_of_not_ge hc
      rw [Probe.horizontal_false_right_of_outerColumn σ 0 c.castSucc hlt]
      exact iff_of_false (by decide) (fun h => hc (Nat.le_of_succ_le_succ h))

/-- Reflection of the right-wall event to a bottom-row tail, before
averaging over the domain-wall measure. -/
theorem rightWall_iff_reflectedBottom {n : ℕ} (σ : Configuration (n + 1))
    (r : Fin (n + 1)) :
    Probe.exitPosition σ r = (n + 1 : ℕ) ↔
      n + 1 - r.val ≤ bottomExit (Configuration.reflectAntiDiagonal (n + 1) σ) := by
  let τ := Configuration.reflectAntiDiagonal (n + 1) σ
  have hWall : Probe.exitPosition σ r = (n + 1 : ℕ) ↔
      σ.val.vertical r.succ (Fin.last n) = true := by
    constructor
    · intro h
      have he : Probe.outerColumn σ r = Fin.last n := by
        apply Fin.ext
        unfold Probe.exitPosition at h
        change (Probe.outerColumn σ r).val = n
        omega
      rw [← he]
      exact Probe.north_outerColumn σ r
    · intro h
      have hm : Fin.last n ∈ Probe.exitColumns σ r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hMax : Fin.last n ≤ Probe.outerColumn σ r := Finset.le_max' _ _ hm
      have hEq := le_antisymm (Fin.le_last (Probe.outerColumn σ r)) hMax
      simp [Probe.exitPosition, hEq]
  have hBit : τ.val.horizontal 0 r.succ.rev = σ.val.vertical r.succ (Fin.last n) := by
    change σ.val.vertical r.succ.rev.rev (0 : Fin (n + 1)).rev =
      σ.val.vertical r.succ (Fin.last n)
    simp
  have hCut : r.succ.rev.val + 1 = n + 1 - r.val := by
    have hr := r.isLt
    simp only [Fin.val_rev, Fin.val_succ]
    omega
  rw [hWall, ← hBit, bottom_horizontal_iff, hCut]

/-- Equation (2.7) in the row convention (s=r+1). -/
theorem rightWall_probability_eq_bottomTail {n : ℕ} (W : Weights) (r : Fin (n + 1)) :
    (∑ σ : Configuration (n + 1), if Probe.exitPosition σ r = (n + 1 : ℕ) then
      Configuration.probability W σ else 0) =
    (∑ σ : Configuration (n + 1), if n + 1 - r.val ≤ bottomExit σ then
      Configuration.probability W σ else 0) := by
  classical
  apply Fintype.sum_equiv (Configuration.reflectAntiDiagonal (n + 1))
  intro σ
  rw [Configuration.probability_reflectAntiDiagonal]
  simp only [rightWall_iff_reflectedBottom]

end SixVertexJams.BoundaryTransform
