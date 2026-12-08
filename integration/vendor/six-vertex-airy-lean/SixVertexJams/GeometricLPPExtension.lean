import SixVertexJams.GeometricLPPEntrance
import SixVertexJams.GeometricRectangleProduct

/-! # Deterministic inequalities for extending a last-passage path -/

namespace SixVertexJams.GeometricLPP

theorem gridHeight_mono_boundary {h v H V : ℕ → ℕ} (w : ℕ → ℕ → ℕ)
    (hh : ∀ i, h i ≤ H i) (hv : ∀ j, v j ≤ V j) (i j : ℕ) :
    gridHeight h v w i j ≤ gridHeight H V w i j := by
  cases i with
  | zero => simpa only [gridHeight_left] using hv j
  | succ i =>
    cases j with
    | zero =>
      rw [gridHeight, gridHeight]
      exact hh (i + 1)
    | succ j =>
      rw [gridHeight_bulk, gridHeight_bulk]
      exact Nat.add_le_add_right
        (max_le_max (gridHeight_mono_boundary w hh hv (i + 1) j)
          (gridHeight_mono_boundary w hh hv i (j + 1))) _
termination_by i + j

theorem lastPassage_clearBoundary_le (m n : ℕ) (x : Rectangle m n) :
    lastPassage m n (clearBoundary x) ≤ lastPassage m n x := by
  simp only [lastPassage_eq_gridHeight, clearBoundary]
  apply gridHeight_mono_boundary <;> intro j <;> simp [gridBoundary, finiteIncrement]

theorem gridHeight_zero_boundary_eq_interior (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    gridHeight (fun _ => 0) (fun _ => 0) w (i + 1) (j + 1) = interiorHeight w i j := by
  cases i with
  | zero =>
    cases j with
    | zero =>
      rw [gridHeight_bulk, gridHeight_left, gridHeight_bottom _ _ _ _ (by rfl), interiorHeight]
      simp
    | succ j =>
      rw [gridHeight_bulk, gridHeight_left, gridHeight_zero_boundary_eq_interior w 0 j, interiorHeight]
      simp
  | succ i =>
    cases j with
    | zero =>
      rw [gridHeight_bulk, gridHeight_bottom _ _ _ _ (by rfl), gridHeight_zero_boundary_eq_interior w i 0,
        interiorHeight]
      simp
    | succ j =>
      rw [gridHeight_bulk, gridHeight_zero_boundary_eq_interior w (i + 1) j,
        gridHeight_zero_boundary_eq_interior w i (j + 1), interiorHeight]
termination_by i + j

theorem lastPassage_zero_boundary_eq_interior (m n : ℕ) (w : Fin (n + 1) → Fin (m + 1) → ℕ) :
    lastPassage (m + 1) (n + 1) (0, 0, w) = interiorHeight (gridWeight w) m n := by
  rw [lastPassage_eq_gridHeight]
  have h (k : ℕ) : gridBoundary (0 : Fin k → ℕ) = fun _ => 0 := by
    funext i
    simp [gridBoundary, finiteIncrement]
  rw [h, h, gridHeight_zero_boundary_eq_interior]

theorem interiorHeight_congr_on {w v : ℕ → ℕ → ℕ} (m n : ℕ)
    (hw : ∀ i ≤ m, ∀ j ≤ n, w i j = v i j) :
    interiorHeight w m n = interiorHeight v m n := by
  cases m with
  | zero =>
    cases n with
    | zero => simpa only [interiorHeight] using hw 0 (le_refl _) 0 (le_refl _)
    | succ n =>
      rw [interiorHeight, interiorHeight]
      rw [interiorHeight_congr_on 0 n (fun i hi j hj => hw i hi j (hj.trans (Nat.le_succ n))),
        hw 0 (le_refl _) (n+1) (le_refl _)]
  | succ m =>
    cases n with
    | zero =>
      rw [interiorHeight, interiorHeight]
      rw [interiorHeight_congr_on m 0 (fun i hi j hj => hw i (hi.trans (Nat.le_succ m)) j hj),
        hw (m+1) (le_refl _) 0 (le_refl _)]
    | succ n =>
      rw [interiorHeight, interiorHeight]
      rw [interiorHeight_congr_on (m+1) n (fun i hi j hj => hw i hi j (hj.trans (Nat.le_succ n))),
        interiorHeight_congr_on m (n+1) (fun i hi j hj => hw i (hi.trans (Nat.le_succ m)) j hj),
        hw (m+1) (le_refl _) (n+1) (le_refl _)]
termination_by m + n

/-- Extending from the site immediately above `(a,b)` adds a disjoint
rectangle of weights to the path bound. This is the extension used for
an upper-tail estimate of the whole row. -/
theorem interiorHeight_add_extension_le (w : ℕ → ℕ → ℕ) (a b i j : ℕ) :
    interiorHeight w a b + interiorHeight (fun u v => w (a + u) (b + 1 + v)) i j ≤
      interiorHeight w (a + i) (b + 1 + j) := by
  let C := interiorHeight w a b
  let W := fun u v => w (a + u) (b + 1 + v)
  change C + interiorHeight W i j ≤ _
  cases i with
  | zero =>
    cases j with
    | zero =>
      change C + interiorHeight W 0 0 ≤ interiorHeight w a (b + 1)
      rw [interiorHeight]
      cases a with
      | zero => rw [interiorHeight]
      | succ a =>
        rw [interiorHeight]
        exact Nat.add_le_add_right (le_max_left _ _) _
    | succ j =>
      have h := interiorHeight_add_extension_le w a b 0 j
      change C + interiorHeight W 0 j ≤ interiorHeight w a (b + 1 + j) at h
      rw [interiorHeight]
      change C + (interiorHeight W 0 j + w a (b + 1 + (j + 1))) ≤
        interiorHeight w a (b + 1 + j + 1)
      rw [← Nat.add_assoc]
      cases a with
      | zero => rw [interiorHeight]; exact Nat.add_le_add_right h _
      | succ a =>
        rw [interiorHeight]
        exact Nat.add_le_add_right (h.trans (le_max_left _ _)) _
  | succ i =>
    cases j with
    | zero =>
      have h := interiorHeight_add_extension_le w a b i 0
      change C + interiorHeight W i 0 ≤ interiorHeight w (a + i) (b + 1) at h
      rw [interiorHeight]
      change C + (interiorHeight W i 0 + w (a + i + 1) (b + 1)) ≤
        interiorHeight w (a + i + 1) (b + 1)
      rw [← Nat.add_assoc, interiorHeight]
      exact Nat.add_le_add_right (h.trans (le_max_right _ _)) _
    | succ j =>
      have h₁ := interiorHeight_add_extension_le w a b (i + 1) j
      have h₂ := interiorHeight_add_extension_le w a b i (j + 1)
      change C + interiorHeight W (i + 1) j ≤ interiorHeight w (a + i + 1) (b + 1 + j) at h₁
      change C + interiorHeight W i (j + 1) ≤ interiorHeight w (a + i) (b + 1 + j + 1) at h₂
      rw [interiorHeight]
      change C + (max (interiorHeight W (i + 1) j) (interiorHeight W i (j + 1)) +
        w (a + i + 1) (b + 1 + j + 1)) ≤ interiorHeight w (a + i + 1) (b + 1 + j + 1)
      rw [interiorHeight, ← Nat.add_assoc]
      exact Nat.add_le_add_right
        (show C + max (interiorHeight W (i + 1) j) (interiorHeight W i (j + 1)) ≤
          max (interiorHeight w (a + i + 1) (b + 1 + j))
            (interiorHeight w (a + i) (b + 1 + j + 1)) by omega) _
termination_by i + j

end SixVertexJams.GeometricLPP
