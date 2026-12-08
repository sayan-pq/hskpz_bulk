import SixVertexJams.GeometricSchurFrontCounts
import SixVertexJams.GeometricLPPContourParameters
import SixVertexJams.GeometricLPPExtension

/-! # The observed exits on the geometric Schur L-shaped front -/

namespace SixVertexJams.GeometricLPP

open SchurProcess

/-- Time of the grid vertex on the top or right part of the front. -/
def exitBulkFrontCut {n : ℕ} : AxisEntrance n n → ℕ :=
  Sum.elim (fun i => n-i.val+1) (fun j => n+1+j.val)

theorem exitBulkFrontCut_range {n : ℕ} (a : AxisEntrance n n) :
    0 < exitBulkFrontCut a ∧ exitBulkFrontCut a ≤ (geometricLShapeWord (n+1)).length := by
  cases a with
  | inl a =>
    simp only [exitBulkFrontCut, Sum.elim_inl, geometricLShapeWord_length]
    omega
  | inr a =>
    have h := a.isLt
    simp only [exitBulkFrontCut, Sum.elim_inr, geometricLShapeWord_length]
    omega

theorem exitBulkFrontCut_eq_coordinateDifference {n : ℕ} (a : AxisEntrance n n) :
    exitBulkFrontCut a = exitBulkWidth a + ((n+1)-exitBulkRows a) := by
  cases a with
  | inl a => simp [exitBulkFrontCut, exitBulkWidth, exitBulkRows]
  | inr a =>
    have h := a.isLt
    simp only [exitBulkFrontCut, Sum.elim_inr, exitBulkWidth, exitBulkRows]
    omega

theorem exitBulkFrontCut_lt_iff {n : ℕ} (a b : AxisEntrance n n) :
    exitBulkFrontCut a < exitBulkFrontCut b ↔
      pngEndpointTime (exitBulkWidth a) (exitBulkRows a) <
        pngEndpointTime (exitBulkWidth b) (exitBulkRows b) := by
  have hRow (a : AxisEntrance n n) : exitBulkRows a ≤ n+1 := by
    cases a <;> simp [exitBulkRows]
  simp only [exitBulkFrontCut_eq_coordinateDifference]
  rw [← Nat.cast_lt (α := ℝ)]
  simp only [Nat.cast_add, Nat.cast_sub (hRow a), Nat.cast_sub (hRow b), pngEndpointTime]
  constructor <;> intro h <;> linarith

/-- The L-shaped front uses exactly the exit endpoints appearing in the contour scaling. -/
theorem boundaryPosition_exitBulkFrontCut {n : ℕ} (a : AxisEntrance n n) :
    boundaryPosition ((geometricLShapeWord (n+1)).take (exitBulkFrontCut a)) (0,n+1) =
      (exitBulkWidth a, exitBulkRows a) := by
  cases a with
  | inl a =>
    simp only [exitBulkFrontCut, exitBulkWidth, exitBulkRows, Sum.elim_inl]
    exact geometricLShapeWord_position_left (n+1) (n-a.val+1) (by omega)
  | inr a =>
    simp only [exitBulkFrontCut, exitBulkWidth, exitBulkRows, Sum.elim_inr]
    rw [geometricLShapeWord_position_right (n+1) a.val a.isLt.le]
    have h := a.isLt
    congr 1
    omega

theorem exitBulkHeight_eq_rskFrontTop {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℕ) (a : AxisEntrance n n) :
    exitBulkHeight w a = rskGridShape (gridWeight w) (exitBulkWidth a) (exitBulkRows a) 0 := by
  rw [rskGridShape_top_eq_gridHeight]
  cases a <;> simp only [exitBulkHeight, exitBulkWidth, exitBulkRows, Sum.elim_inl, Sum.elim_inr] <;>
    rw [gridHeight_zero_boundary_eq_interior]

theorem rskGridShape_antitone (w : ℕ → ℕ → ℕ) (p q : ℕ) :
    Antitone (rskGridShape w p q) := by
  cases p with
  | zero => simp [zeroShape, Antitone]
  | succ p => exact (rskGridShape_interlaces w p q).1.outer_antitone

/-- Any rank at or beyond the width is empty. -/
theorem rskGridShape_truncated_width (w : ℕ → ℕ → ℕ) (p q : ℕ) :
    ShapeTruncated p (rskGridShape w p q) := by
  induction p with
  | zero => simpa using zeroShape_truncated 0
  | succ p ih => exact (rskGridShape_interlaces w p q).1.truncated_outer ih

/-- Positive particles are unchanged by extending the empty lower ranks. -/
theorem shapeParticles_mem_iff_of_truncated {s : Shape} {b r r' : ℕ}
    (h : ShapeTruncated b s) (hr : b ≤ r) (hr' : b ≤ r') {x : ℤ} (hx : 0 < x) :
    (∃ j : Fin r, shapeParticles s r j = x) ↔ ∃ j : Fin r', shapeParticles s r' j = x := by
  have hMove (u v : ℕ) (hv : b ≤ v) (j : Fin u) (hj : shapeParticles s u j = x) :
      ∃ k : Fin v, shapeParticles s v k = x := by
    have hJ : j.val < b := by
      by_contra! hfalse
      unfold shapeParticles at hj
      rw [h _ hfalse, Nat.cast_zero] at hj
      omega
    exact ⟨⟨j.val,hJ.trans_le hv⟩,hj⟩
  exact ⟨fun ⟨j,hj⟩ => hMove r r' hr' j hj, fun ⟨j,hj⟩ => hMove r' r hr j hj⟩

end SixVertexJams.GeometricLPP
