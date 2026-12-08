import SixVertexJams.GeometricLPPVariational
import SixVertexJams.GeometricLPPExitEnvelope

/-! # Reversal and transposition of the homogeneous exit process -/

namespace SixVertexJams.GeometricLPP

open MeasureTheory Set Finset Filter
open scoped ENNReal Topology

noncomputable section

def transposeBulk {m n : ℕ} (w : Fin n → Fin m → ℕ) : Fin m → Fin n → ℕ :=
  fun i j => w j i

theorem transposeBulk_involutive {m n : ℕ} (w : Fin n → Fin m → ℕ) :
    transposeBulk (transposeBulk w) = w := rfl

def reverseBulk {m n : ℕ} (w : Fin n → Fin m → ℕ) : Fin n → Fin m → ℕ :=
  fun j i => w j.rev i.rev

theorem reverseBulk_involutive {m n : ℕ} (w : Fin n → Fin m → ℕ) :
    reverseBulk (reverseBulk w) = w := by funext j i; simp [reverseBulk]

theorem geometricBulkLaw_map_transpose (m n : ℕ) {d : ℝ≥0∞} (hd : d < 1) :
    (geometricBulkLaw m n d).map transposeBulk = geometricBulkLaw n m d := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have h : transposeBulk ⁻¹' {x} = {transposeBulk x} := by
    ext w
    constructor
    · intro hw
      change transposeBulk w = x at hw
      exact congrArg transposeBulk hw
    · intro hw
      change w = transposeBulk x at hw
      simp [hw, transposeBulk_involutive]
  rw [h, geometricBulkLaw_apply_singleton hd, geometricBulkLaw_apply_singleton hd]
  exact Finset.prod_comm

theorem geometricBulkLaw_map_reverse (m n : ℕ) {d : ℝ≥0∞} (hd : d < 1) :
    (geometricBulkLaw m n d).map reverseBulk = geometricBulkLaw m n d := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have h : reverseBulk ⁻¹' {x} = {reverseBulk x} := by
    ext w
    constructor
    · intro hw
      change reverseBulk w = x at hw
      exact (reverseBulk_involutive w).symm.trans (congrArg reverseBulk hw)
    · intro hw
      change w = reverseBulk x at hw
      simp [hw, reverseBulk_involutive]
  rw [h, geometricBulkLaw_apply_singleton hd, geometricBulkLaw_apply_singleton hd]
  simp only [reverseBulk]
  calc
    _ = ∏ j : Fin n, ∏ i : Fin m, geometricWeight d (x j.rev i) := by
      apply Finset.prod_congr rfl
      intro j _
      exact Equiv.prod_comp (Fin.revPerm : Fin m ≃ Fin m) (fun i => geometricWeight d (x j.rev i))
    _ = _ := Equiv.prod_comp (Fin.revPerm : Fin n ≃ Fin n)
      (fun j => ∏ i, geometricWeight d (x j i))

theorem interiorHeight_gridWeight_transpose {m n : ℕ} (w : Fin n → Fin m → ℕ)
    {i j : ℕ} (hi : i < n) (hj : j < m) :
    interiorHeight (gridWeight (transposeBulk w)) i j = interiorHeight (gridWeight w) j i := by
  rw [interiorHeight_transpose (gridWeight w) j i]
  apply interiorHeight_congr_on
  intro a ha b hb
  let ai : Fin n := ⟨a, ha.trans_lt hi⟩
  let bi : Fin m := ⟨b, hb.trans_lt hj⟩
  change gridWeight (transposeBulk w) ai bi = gridWeight w bi ai
  rw [gridWeight_apply, gridWeight_apply]
  rfl

theorem interiorHeight_gridWeight_reverse {m n : ℕ} (w : Fin (n+1) → Fin (m+1) → ℕ)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    interiorHeight (gridWeight (reverseBulk w)) i j =
      interiorHeight (reflectedBulk (gridWeight w) m n) i j := by
  apply interiorHeight_congr_on
  intro a ha b hb
  let ai : Fin (m+1) := ⟨a, Nat.lt_succ_of_le (ha.trans hi)⟩
  let bi : Fin (n+1) := ⟨b, Nat.lt_succ_of_le (hb.trans hj)⟩
  have hia : (ai.rev : ℕ) = m - a := by simp [Fin.val_rev, ai]
  have hib : (bi.rev : ℕ) = n - b := by simp [Fin.val_rev, bi]
  change gridWeight (reverseBulk w) ai bi = gridWeight w (m-a) (n-b)
  rw [← hia, ← hib]
  rw [gridWeight_apply, gridWeight_apply]
  rfl

def verticalExitScore {n : ℕ} (q : ℝ) (w : Fin (n+1) → Fin (n+1) → ℕ) (s : ℕ) : ℝ :=
  (interiorHeight (gridWeight w) n (n-s) : ℝ) -
    ((n-s+1 : ℕ) + (n+1 : ℕ) : ℝ) * geometricMean q 0

theorem verticalExitScore_eq_horizontal_transpose {n : ℕ} (q : ℝ)
    (w : Fin (n+1) → Fin (n+1) → ℕ) (s : ℕ) :
    verticalExitScore q w s = horizontalExitScore q (transposeBulk w) s := by
  rw [verticalExitScore, horizontalExitScore, interiorHeight_gridWeight_transpose w (by omega) (by omega)]

end

end SixVertexJams.GeometricLPP
