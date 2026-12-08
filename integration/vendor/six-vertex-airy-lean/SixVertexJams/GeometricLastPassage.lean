import SixVertexJams.GeometricBurkeRectangle

/-!
# The max-plus last-passage height of a geometric rectangle
-/

namespace SixVertexJams.GeometricLPP

noncomputable section

/-- The height profile of a horizontal sequence of increments. -/
def incrementProfile : (m : ℕ) → ℕ → (Fin m → ℕ) → Fin (m + 1) → ℕ
  | 0, base, _ => fun _ => base
  | m + 1, base, h => Fin.cons base
      (incrementProfile m (base + h 0) (fun i => h i.succ))

theorem incrementProfile_last (m : ℕ) (base : ℕ) (h : Fin m → ℕ) :
    incrementProfile m base h (Fin.last m) = base + ∑ i, h i := by
  induction m generalizing base with
  | zero => simp [incrementProfile]
  | succ m ih =>
      rw [← Fin.succ_last]
      simp only [incrementProfile, Fin.cons_succ, ih, Fin.sum_univ_succ]
      omega

/-- Advance the height profile by a row of max-plus updates. At the next
vertex the greater of the old-row height and the current-row height is
augmented by the cell weight. -/
def advancePassageRow : (m : ℕ) → (Fin (m + 1) → ℕ) → ℕ → (Fin m → ℕ) →
    Fin (m + 1) → ℕ
  | 0, _, left, _ => fun _ => left
  | m + 1, below, left, weight =>
      let next := max (below (0 : Fin (m + 1)).succ) left + weight 0
      Fin.cons left (advancePassageRow m (fun i => below i.succ) next (fun i => weight i.succ))

theorem advancePassageRow_profile (m : ℕ) (base : ℕ) (x : Row m) :
    advancePassageRow m (incrementProfile m base x.1) (base + x.2.1) x.2.2 =
      incrementProfile m (base + x.2.1) (sweepRow m x).1 := by
  induction m generalizing base with
  | zero => rfl
  | succ m ih =>
      let z := localBurke (x.1 0) x.2.1 (x.2.2 0)
      let y : Row m := (fun i => x.1 i.succ, (z.2.1, fun i => x.2.2 i.succ))
      have hbase : (base + x.2.1) + z.1 = (base + x.1 0) + z.2.1 := by
        dsimp only [z, localBurke]
        omega
      have hNext :
          max (base + x.1 0) (base + x.2.1) + x.2.2 0 = (base + x.1 0) + z.2.1 := by
        dsimp only [z, localBurke]
        omega
      have hnext (h : Fin m → ℕ) (b : ℕ) : incrementProfile m b h 0 = b := by
        cases m <;> simp [incrementProfile, Fin.cons_zero]
      dsimp only [advancePassageRow, incrementProfile, sweepRow]
      simp only [Fin.cons_zero, Fin.cons_succ, hnext]
      rw [show (localBurke (x.1 0) x.2.1 (x.2.2 0)) = z from rfl, hbase, hNext]
      exact congrArg (Fin.cons (α := fun _ => ℕ) (base + x.2.1)) (ih (base + x.1 0) y)

/-- Run the max-plus recursion over all rows, keeping track of the
left-boundary height at each row. -/
def passageTop : (m n : ℕ) → (Fin (m + 1) → ℕ) →
    ℕ → (Fin n → ℕ) → (Fin n → Fin m → ℕ) → (Fin (m + 1) → ℕ)
  | _, 0, below, _, _, _ => below
  | m, n + 1, below, base, left, weight =>
      let nextBase := base + left 0
      let next := advancePassageRow m below nextBase (weight 0)
      passageTop m n next nextBase (fun i => left i.succ) (fun i => weight i.succ)

theorem passageTop_profile (m n : ℕ) (base : ℕ) (x : Rectangle m n) :
    passageTop m n (incrementProfile m base x.1) base x.2.1 x.2.2 =
      incrementProfile m (base + ∑ j, x.2.1 j) (sweepRectangle m n x).1 := by
  induction n generalizing base with
  | zero => simp [passageTop, sweepRectangle]
  | succ n ih =>
      let r := sweepRow m (x.1, (x.2.1 0, x.2.2 0))
      let y : Rectangle m n := (r.1, (fun i => x.2.1 i.succ, fun i => x.2.2 i.succ))
      have hr := advancePassageRow_profile m base (x.1, (x.2.1 0, x.2.2 0))
      change advancePassageRow m (incrementProfile m base x.1) (base + x.2.1 0) (x.2.2 0) =
        incrementProfile m (base + x.2.1 0) r.1 at hr
      dsimp only [passageTop, sweepRectangle]
      rw [hr]
      change passageTop m n (incrementProfile m (base + x.2.1 0) y.1) (base + x.2.1 0)
        y.2.1 y.2.2 = incrementProfile m (base + ∑ j, x.2.1 j) (sweepRectangle m n y).1
      rw [ih, Fin.sum_univ_succ]
      dsimp only [y]
      rw [Nat.add_assoc]

/-- Endpoint of the usual max-plus last-passage recursion, with origin
height zero and the two input boundaries accumulated by ordinary sums. -/
def lastPassage (m n : ℕ) (x : Rectangle m n) : ℕ :=
  passageTop m n (incrementProfile m 0 x.1) 0 x.2.1 x.2.2 (Fin.last m)

theorem lastPassage_eq_left_add_top (m n : ℕ) (x : Rectangle m n) :
    lastPassage m n x = (∑ j, x.2.1 j) + ∑ i, (sweepRectangle m n x).1 i := by
  rw [lastPassage, passageTop_profile, incrementProfile_last, zero_add]

theorem lastPassage_eq_bottom_add_right (m n : ℕ) (x : Rectangle m n) :
    lastPassage m n x = (∑ i, x.1 i) + ∑ j, (sweepRectangle m n x).2.1 j := by
  rw [lastPassage_eq_left_add_top, add_comm (∑ j, x.2.1 j)]
  exact sweepRectangle_conserves_passage m n x

end

end SixVertexJams.GeometricLPP
