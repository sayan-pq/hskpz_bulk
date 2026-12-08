import SixVertexJams.GeometricLPPReflect

/-!
# Last-passage variational formula with a common reflected bulk

Reflecting the bulk about the terminal vertex simultaneously turns every
bulk continuation in the entrance formula into a passage from one common
origin. The endpoint set is the top and right sides of the rectangle.
-/

namespace SixVertexJams.GeometricLPP

theorem interiorHeight_congr_rectangle (w w' : ℕ → ℕ → ℕ) (i j : ℕ)
    (hw : ∀ a ≤ i, ∀ b ≤ j, w a b = w' a b) :
    interiorHeight w i j = interiorHeight w' i j := by
  match i, j with
  | 0, 0 => simpa only [interiorHeight] using hw 0 le_rfl 0 le_rfl
  | i + 1, 0 =>
    rw [interiorHeight, interiorHeight, interiorHeight_congr_rectangle w w' i 0
      (fun a ha b hb => hw a (le_trans ha (Nat.le_succ _)) b hb), hw _ le_rfl _ le_rfl]
  | 0, j + 1 =>
    rw [interiorHeight, interiorHeight, interiorHeight_congr_rectangle w w' 0 j
      (fun a ha b hb => hw a ha b (le_trans hb (Nat.le_succ _))), hw _ le_rfl _ le_rfl]
  | i + 1, j + 1 =>
    rw [interiorHeight, interiorHeight,
      interiorHeight_congr_rectangle w w' (i + 1) j
        (fun a ha b hb => hw a ha b (le_trans hb (Nat.le_succ _))),
      interiorHeight_congr_rectangle w w' i (j + 1)
        (fun a ha b hb => hw a (le_trans ha (Nat.le_succ _)) b hb), hw _ le_rfl _ le_rfl]
termination_by i + j

theorem interiorHeight_transpose (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    interiorHeight w i j = interiorHeight (fun a b => w b a) j i := by
  match i, j with
  | 0, 0 => rw [interiorHeight, interiorHeight]
  | i + 1, 0 => rw [interiorHeight, interiorHeight, interiorHeight_transpose w i 0]
  | 0, j + 1 => rw [interiorHeight, interiorHeight, interiorHeight_transpose w 0 j]
  | i + 1, j + 1 => rw [interiorHeight, interiorHeight, interiorHeight_transpose w (i + 1) j,
      interiorHeight_transpose w i (j + 1), max_comm]
termination_by i + j

theorem interiorHeight_reflect_shift (w : ℕ → ℕ → ℕ) (a b i j : ℕ) :
    interiorHeight (fun x y => w (a + x) (b + y)) i j =
      interiorHeight (fun x y => w (a + i - x) (b + j - y)) i j := by
  let W (x y : ℤ) := w ((a : ℤ) + x).toNat ((b : ℤ) + y).toNat
  have hStart (x y : ℕ) : W x y = w (a + x) (b + y) := by simp only [W, ← Int.natCast_add, Int.toNat_natCast]
  have hEnd (x : ℕ) (hx : x ≤ i) (y : ℕ) (hy : y ≤ j) :
      reflectGridWeight W i j x y = w (a + i - x) (b + j - y) := by
    change w ((a : ℤ) + ((i : ℤ) - x)).toNat ((b : ℤ) + ((j : ℤ) - y)).toNat = _
    have hx' : ((a : ℤ) + ((i : ℤ) - x)).toNat = a + i - x := by omega
    have hy' : ((b : ℤ) + ((j : ℤ) - y)).toNat = b + j - y := by omega
    rw [hx', hy']
  calc
    _ = interiorHeight (fun x y : ℕ => W x y) i j :=
      interiorHeight_congr_rectangle _ _ _ _ (fun x _ y _ => (hStart x y).symm)
    _ = interiorHeight (fun x y : ℕ => reflectGridWeight W i j x y) i j :=
      (interiorHeight_reflect W i j).symm
    _ = _ := interiorHeight_congr_rectangle _ _ _ _ hEnd

def reflectedBulk (w : ℕ → ℕ → ℕ) (m n : ℕ) : ℕ → ℕ → ℕ :=
  fun x y => w (m - x) (n - y)

/-- Every score uses the same reflected bulk process, evaluated at a
point on one of the two sides through the terminal point. -/
def reflectedEntranceScore (h v : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (m n : ℕ) :
    AxisEntrance m n → ℕ
  | .inl a => h (a.val + 1) + interiorHeight (reflectedBulk w m n) (m - a.val) n
  | .inr a => v (a.val + 1) + interiorHeight (reflectedBulk w m n) m (n - a.val)

theorem entranceScore_eq_reflected (h v : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (m n : ℕ)
    (s : AxisEntrance m n) :
    entranceScore h v w m n s = reflectedEntranceScore h v w m n s := by
  cases s with
  | inl s =>
    simp only [entranceScore, reflectedEntranceScore]
    have H := interiorHeight_reflect_shift w s.val 0 (m - s.val) n
    simpa only [zero_add, Nat.add_sub_of_le (show s.val ≤ m by omega), reflectedBulk] using
      congrArg (h (s.val + 1) + ·) H
  | inr s =>
    simp only [entranceScore, reflectedEntranceScore]
    have H := interiorHeight_reflect_shift (fun x y => w y x) s.val 0 (n - s.val) m
    rw [show (fun i j => w j (s.val + i)) = (fun i j => (fun x y => w y x) (s.val + i) (0 + j)) by
      simp only [zero_add], H]
    simp only [zero_add, Nat.add_sub_of_le (show s.val ≤ n by omega)]
    rw [interiorHeight_transpose (fun x y => w (m - y) (n - x))]
    rfl

/-- The exact variational formula for a finite geometric rectangle. -/
theorem lastPassage_eq_sup_reflectedEntranceScore (m n : ℕ) (x : Rectangle (m + 1) (n + 1)) :
    lastPassage (m + 1) (n + 1) x =
      (Finset.univ : Finset (AxisEntrance m n)).sup
        (reflectedEntranceScore (gridBoundary x.1) (gridBoundary x.2.1) (gridWeight x.2.2) m n) := by
  rw [lastPassage_eq_sup_entranceScore]
  congr 1
  funext s
  exact entranceScore_eq_reflected _ _ _ _ _ s

end SixVertexJams.GeometricLPP
