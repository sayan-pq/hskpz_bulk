import SixVertexJams.GeometricExitMeshComparison

/-! # Continuation bounds use the ordinary one-point marginal -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory
open scoped ENNReal

noncomputable section

def centeredRectangularBulk (q s : ℝ) {M N : ℕ} (w : Fin N → Fin M → ℕ) : ℝ :=
  ((interiorHeight (gridWeight w) (M-1) (N-1) : ℝ) -
    ((M:ℝ) + N) * geometricBoundaryMean q) / s

def centeredRectangularBulkLaw (q s : ℝ) (M N : ℕ) (d : ℝ≥0∞) : Measure ℝ :=
  (geometricBulkLaw M N d).map (centeredRectangularBulk q s)

theorem RoundedExitMesh.map_centeredContinuation_left {n m : ℕ} (mesh : RoundedExitMesh n m)
    (hm : n < m) (q : ℝ) (a : Fin (n+1)) {d : ℝ≥0∞} (hd : d < 1) :
    (freshCellLaw (n+1) (m+1) d).map (fun post => mesh.centeredContinuation hm q post (.inl a)) =
      centeredRectangularBulkLaw q (geometricEdgeVertical q (n+1))
        ((m-(mesh.left a).val)-(n-a.val)+1) (m-n) d := by
  let i := n-a.val
  let j := m-(mesh.left a).val
  let W := j-i+1
  let H := m-n
  have ha := a.isLt
  have ht := mesh.left_le a
  let e := readFreshRect (N := n+1) (M := m+1) (width := W) (height := H)
    i (n+1) (by dsimp [i,j,W]; omega) (by dsimp [H]; omega) (Or.inr le_rfl)
  have he : MeasurePreserving e (freshCellLaw (n+1) (m+1) d) (geometricBulkLaw W H d) :=
    measurePreserving_readFreshRect i (n+1) (by dsimp [i,j,W]; omega) (by dsimp [H]; omega)
      (Or.inr le_rfl) hd
  have hCast : (W : ℝ) + (H : ℝ) =
      2*((m:ℝ)-n) + exitIndex (.inl a : AxisEntrance n n) -
        exitIndex (mesh.target (.inl a)) + 1 := by
    have hid : i ≤ j := by dsimp [i,j]; omega
    have h1 : a.val ≤ n := by omega
    have h2 : (mesh.left a).val ≤ m := by omega
    dsimp only [i, j, W, H, exitIndex, RoundedExitMesh.target, Sum.map_inl, Sum.elim_inl] at *
    rw [Nat.cast_add, Nat.cast_sub hid, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub hm.le]
    push_cast
    ring
  have hFun : (fun post => mesh.centeredContinuation hm q post (.inl a)) =
      centeredRectangularBulk q (geometricEdgeVertical q (n+1)) ∘ e := by
    funext post
    dsimp only [RoundedExitMesh.centeredContinuation, RoundedExitMesh.continuationHeight,
      Function.comp_apply, centeredRectangularBulk]
    rw [hCast]
    dsimp only [W, H, i, j]
    simp [e]
    ring
  rw [hFun, ← Measure.map_map (measurable_of_countable _) he.measurable, he.map_eq]
  rfl

theorem RoundedExitMesh.map_centeredContinuation_right {n m : ℕ} (mesh : RoundedExitMesh n m)
    (hm : n < m) (q : ℝ) (a : Fin (n+1)) {d : ℝ≥0∞} (hd : d < 1) :
    (freshCellLaw (n+1) (m+1) d).map (fun post => mesh.centeredContinuation hm q post (.inr a)) =
      centeredRectangularBulkLaw q (geometricEdgeVertical q (n+1))
        (m-n) ((m-(mesh.right a).val)-(n-a.val)+1) d := by
  let i := n-a.val
  let j := m-(mesh.right a).val
  let W := m-n
  let H := j-i+1
  have ha := a.isLt
  have ht := mesh.right_le a
  let e := readFreshRect (N := n+1) (M := m+1) (width := W) (height := H)
    (n+1) i (by dsimp [W]; omega) (by dsimp [i,j,H]; omega) (Or.inl le_rfl)
  have he : MeasurePreserving e (freshCellLaw (n+1) (m+1) d) (geometricBulkLaw W H d) :=
    measurePreserving_readFreshRect (n+1) i (by dsimp [W]; omega) (by dsimp [i,j,H]; omega)
      (Or.inl le_rfl) hd
  have hCast : (W : ℝ) + (H : ℝ) =
      2*((m:ℝ)-n) + exitIndex (.inr a : AxisEntrance n n) -
        exitIndex (mesh.target (.inr a)) + 1 := by
    have hid : i ≤ j := by dsimp [i,j]; omega
    have h1 : a.val ≤ n := by omega
    have h2 : (mesh.right a).val ≤ m := by omega
    dsimp only [i, j, W, H, exitIndex, RoundedExitMesh.target, Sum.map_inr, Sum.elim_inr] at *
    rw [Nat.cast_add, Nat.cast_sub hid, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub hm.le]
    push_cast
    ring
  have hFun : (fun post => mesh.centeredContinuation hm q post (.inr a)) =
      centeredRectangularBulk q (geometricEdgeVertical q (n+1)) ∘ e := by
    funext post
    dsimp only [RoundedExitMesh.centeredContinuation, RoundedExitMesh.continuationHeight,
      Function.comp_apply, centeredRectangularBulk]
    rw [hCast]
    dsimp only [W, H, i, j]
    simp [e]
    ring
  rw [hFun, ← Measure.map_map (measurable_of_countable _) he.measurable, he.map_eq]
  rfl

end

end SixVertexJams.GeometricLPP
