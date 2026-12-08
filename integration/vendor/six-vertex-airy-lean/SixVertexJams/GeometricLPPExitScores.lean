import SixVertexJams.GeometricLPPVariational
import SixVertexJams.GeometricLPPBoundaryLimit

/-!
# Boundary exit scores in the critical space and height scales
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators

noncomputable section

def reflectBulkOnly (m n : ℕ) (x : Rectangle m n) : Rectangle m n :=
  (x.1, x.2.1, fun j i => x.2.2 j.rev i.rev)

theorem reflectBulkOnly_involutive (m n : ℕ) : Function.Involutive (reflectBulkOnly m n) := by
  intro x
  rcases x with ⟨h, v, w⟩
  simp [reflectBulkOnly]

theorem rectangleWeight_reflectBulkOnly (m n : ℕ) (p v d : ℝ≥0∞) (x : Rectangle m n) :
    rectangleWeight m n p v d (reflectBulkOnly m n x) = rectangleWeight m n p v d x := by
  unfold rectangleWeight reflectBulkOnly
  dsimp only
  have hRow (j : Fin n) : (∏ i : Fin m, geometricWeight d (x.2.2 j.rev i.rev)) =
      ∏ i : Fin m, geometricWeight d (x.2.2 j.rev i) :=
    Equiv.prod_comp (Fin.revPerm : Fin m ≃ Fin m) (fun i => geometricWeight d (x.2.2 j.rev i))
  simp_rw [hRow]
  let f (j : Fin n) := ∏ i : Fin m, geometricWeight d (x.2.2 j i)
  have he : (∏ j : Fin n, f j.rev) = ∏ j : Fin n, f j :=
    Equiv.prod_comp (Fin.revPerm : Fin n ≃ Fin n) f
  change _ * (_ * (∏ j : Fin n, f j.rev)) = _ * (_ * ∏ j : Fin n, f j)
  rw [he]

theorem rectangleLaw_map_reflectBulkOnly (m n : ℕ) (p v d : ℝ≥0∞) :
    (rectangleLaw m n p v d).map (reflectBulkOnly m n) = rectangleLaw m n p v d := by
  let e := (reflectBulkOnly_involutive m n).toPerm
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_of_countable _), lintegral_rectangleLaw, lintegral_rectangleLaw]
  calc
    _ = ∑' x, rectangleWeight m n p v d (reflectBulkOnly m n x) * f (reflectBulkOnly m n x) :=
      tsum_congr fun x => by rw [rectangleWeight_reflectBulkOnly]
    _ = _ := e.tsum_eq (fun x : Rectangle m n => rectangleWeight m n p v d x * f x)

theorem gridWeight_reflectBulkOnly (m n : ℕ) (x : Rectangle (m+1) (n+1))
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    gridWeight (reflectBulkOnly (m+1) (n+1) x).2.2 i j =
      reflectedBulk (gridWeight x.2.2) m n i j := by
  let I : Fin (m+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  let J : Fin (n+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  change gridWeight (reflectBulkOnly (m+1) (n+1) x).2.2 I J =
    gridWeight x.2.2 (m - I.val) (n - J.val)
  rw [gridWeight_apply]
  change x.2.2 J.rev I.rev = gridWeight x.2.2 (m - I.val) (n - J.val)
  have hI : I.rev.val = m - I.val := by simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]
  have hJ : J.rev.val = n - J.val := by simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]
  rw [← hI, ← hJ, gridWeight_apply]

def exitIndex {n : ℕ} (a : AxisEntrance n n) : ℕ :=
  Sum.elim (fun i => i.val + 1) (fun j => j.val + 1) a

def exitTime (q : ℝ) (n : ℕ) (a : AxisEntrance n n) : ℝ :=
  (Sum.elim (fun i => -((i.val : ℝ) + 1)) (fun j => (j.val : ℝ) + 1) a) /
    geometricEdgeHorizontal q (n+1)

def exitBoundaryHeight {n : ℕ} (h v : Fin (n+1) → ℕ) (a : AxisEntrance n n) : ℕ :=
  Sum.elim (fun i => gridBoundary h (i.val+1)) (fun j => gridBoundary v (j.val+1)) a

def exitBulkHeight {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℕ) (a : AxisEntrance n n) : ℕ :=
  Sum.elim (fun i => interiorHeight (gridWeight w) (n-i.val) n)
    (fun j => interiorHeight (gridWeight w) n (n-j.val)) a

/-- Center the boundary and the bulk separately by the common diagonal tangent. -/
def centeredExitBoundary (q : ℝ) {n : ℕ} (h v : Fin (n+1) → ℕ) (a : AxisEntrance n n) : ℝ :=
  ((exitBoundaryHeight h v a : ℝ) - geometricBoundaryMean q * exitIndex a) /
    geometricEdgeVertical q (n+1)

def centeredExitBulk (q : ℝ) {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℕ)
    (a : AxisEntrance n n) : ℝ :=
  ((exitBulkHeight w a : ℝ) - geometricBoundaryMean q * (2 * (n+1 : ℝ) - exitIndex a)) /
    geometricEdgeVertical q (n+1)

def centeredExitScore (q : ℝ) {n : ℕ} (x : Rectangle (n+1) (n+1)) (a : AxisEntrance n n) : ℝ :=
  centeredExitBoundary q x.1 x.2.1 a + centeredExitBulk q x.2.2 a

theorem centeredExitScore_eq (q : ℝ) {n : ℕ} (x : Rectangle (n+1) (n+1)) (a : AxisEntrance n n) :
    centeredExitScore q x a =
      ((exitBoundaryHeight x.1 x.2.1 a : ℝ) + exitBulkHeight x.2.2 a -
        (n+1 : ℝ) * geometricDiagonalSpeed q) / geometricEdgeVertical q (n+1) := by
  unfold centeredExitScore centeredExitBoundary centeredExitBulk
  rw [← add_div]
  congr 1
  unfold geometricDiagonalSpeed geometricBoundaryMean
  ring

def scaledRectangleHeight (q : ℝ) {n : ℕ} (x : Rectangle (n+1) (n+1)) : ℝ :=
  ((lastPassage (n+1) (n+1) x : ℝ) - (n+1 : ℝ) * geometricDiagonalSpeed q) /
    geometricEdgeVertical q (n+1)

theorem scaledRectangleHeight_eq_exitMaximum {q : ℝ} (hq : 0 < q) (h₁ : q < 1)
    {n : ℕ} (x : Rectangle (n+1) (n+1)) :
    scaledRectangleHeight q x =
      (Finset.univ : Finset (AxisEntrance n n)).sup' ⟨Sum.inl 0, Finset.mem_univ _⟩
        (centeredExitScore q (reflectBulkOnly (n+1) (n+1) x)) := by
  let F : Finset (AxisEntrance n n) := Finset.univ
  let hF : F.Nonempty := ⟨Sum.inl 0, Finset.mem_univ _⟩
  let score := reflectedEntranceScore (gridBoundary x.1) (gridBoundary x.2.1) (gridWeight x.2.2) n n
  let X := reflectBulkOnly (n+1) (n+1) x
  have h (a : AxisEntrance n n) : score a = exitBoundaryHeight X.1 X.2.1 a + exitBulkHeight X.2.2 a := by
    cases a with
    | inl a =>
      change gridBoundary x.1 (a.val+1) + interiorHeight (reflectedBulk (gridWeight x.2.2) n n) (n-a.val) n =
        gridBoundary x.1 (a.val+1) + interiorHeight (gridWeight X.2.2) (n-a.val) n
      congr 1
      exact interiorHeight_congr_rectangle _ _ _ _ fun i hi j hj =>
        (gridWeight_reflectBulkOnly n n x (hi.trans (Nat.sub_le ..)) hj).symm
    | inr a =>
      change gridBoundary x.2.1 (a.val+1) + interiorHeight (reflectedBulk (gridWeight x.2.2) n n) n (n-a.val) =
        gridBoundary x.2.1 (a.val+1) + interiorHeight (gridWeight X.2.2) n (n-a.val)
      congr 1
      exact interiorHeight_congr_rectangle _ _ _ _ fun i hi j hj =>
        (gridWeight_reflectBulkOnly n n x hi (hj.trans (Nat.sub_le ..))).symm
  have hEq (a : AxisEntrance n n) : centeredExitScore q X a =
      ((score a : ℝ) - (n+1 : ℝ) * geometricDiagonalSpeed q) / geometricEdgeVertical q (n+1) := by
    rw [centeredExitScore_eq, h, Nat.cast_add]
  have hPos := geometricEdgeVertical_pos hq h₁ (Nat.succ_pos n)
  let f (u : ℕ) := ((u : ℝ) - (n+1 : ℝ) * geometricDiagonalSpeed q) / geometricEdgeVertical q (n+1)
  have hf : Monotone f := fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast h) _) hPos.le
  change f (lastPassage (n+1) (n+1) x) = F.sup' hF (centeredExitScore q X)
  rw [lastPassage_eq_sup_reflectedEntranceScore, ← Finset.sup'_eq_sup hF]
  have hh : centeredExitScore q X = f ∘ score := funext hEq
  rw [hh]
  exact Finset.comp_sup'_eq_sup'_comp hF f hf.map_sup

end

end SixVertexJams.GeometricLPP
