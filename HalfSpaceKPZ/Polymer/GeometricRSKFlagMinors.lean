module

public import HalfSpaceKPZ.Polymer.PolymerStripTransfer
public import HalfSpaceKPZ.Polymer.GeometricRSKMinors

/-! # Greene's recurrence for the flag minors of the row transfer matrix -/

public section

namespace HalfSpaceKPZ.Polymer

/-- The flag minor with k starting columns at the left edge and k terminal
columns at the right edge of the prefix of width j. -/
@[expose] def stripFlagMinor {n : ℕ} (rows : List (Fin n → ℝ)) (k j : ℕ) : ℝ :=
  if h : k ≤ j ∧ j ≤ n then
    ((stripTransfer rows).submatrix (fun i : Fin k ↦ Fin.castLE (h.1.trans h.2) i)
      (fun i : Fin k ↦ ⟨j - k + i.val, by omega⟩)).det
  else 0

@[simp] theorem stripFlagMinor_zero {n : ℕ} (rows : List (Fin n → ℝ)) {j : ℕ} (hj : j ≤ n) :
    stripFlagMinor rows 0 j = 1 := by
  rw [stripFlagMinor, dite_eq_left ⟨Nat.zero_le _, hj⟩, Matrix.det_fin_zero]

theorem stripFlagMinor_one {n j : ℕ} (rows : List (Fin (n + 1) → ℝ))
    (hj : 1 ≤ j) (hjn : j ≤ n + 1) :
    stripFlagMinor rows 1 j = stripTransfer rows 0 ⟨j - 1, by omega⟩ := by
  rw [stripFlagMinor, dite_eq_left ⟨hj, hjn⟩, Matrix.det_fin_one]
  rfl

/-- The one-path flag minors include the left-edge recurrence. -/
theorem stripFlagMinor_one_append_recurrence {n j : ℕ} (rows : List (Fin (n + 1) → ℝ))
    (w : Fin (n + 1) → ℝ) (hj : 1 ≤ j) (hjn : j ≤ n + 1) :
    stripFlagMinor (rows ++ [w]) 1 j =
      w ⟨j - 1, by omega⟩ *
        (stripFlagMinor rows 1 j + stripFlagMinor (rows ++ [w]) 1 (j - 1)) := by
  rw [stripFlagMinor_one _ hj hjn, stripFlagMinor_one _ hj hjn]
  by_cases he : j = 1
  · subst j
    rw [stripFlagMinor, dite_eq_right (by omega : ¬ (1 ≤ 1 - 1 ∧ 1 - 1 ≤ n + 1)), add_zero]
    exact stripTransfer_append_column_zero rows w 0
  · rw [stripFlagMinor_one _ (by omega) (by omega)]
    let c : Fin n := ⟨j - 1 - 1, by omega⟩
    have hc : c.succ = (⟨j - 1, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      change j - 1 - 1 + 1 = j - 1
      omega
    rw [← hc]
    exact stripTransfer_append_column_succ rows w 0 c

/-- The flag-minor recurrence in the range of at least two paths. It includes
width equal to the order, via the zero convention for too narrow a prefix. -/
theorem stripFlagMinor_append_recurrence {n q j : ℕ} (rows : List (Fin (n + 1) → ℝ))
    (w : Fin (n + 1) → ℝ) (hw : ∀ i, w i ≠ 0) (hkj : q + 2 ≤ j) (hjn : j ≤ n + 1) :
    stripFlagMinor (rows ++ [w]) (q + 2) j * stripFlagMinor rows (q + 1) (j - 1) =
      w ⟨j - 1, by omega⟩ *
        (stripFlagMinor rows (q + 2) j * stripFlagMinor (rows ++ [w]) (q + 1) (j - 1) +
         stripFlagMinor (rows ++ [w]) (q + 2) (j - 1) * stripFlagMinor rows (q + 1) j) := by
  let start := j - (q + 2)
  let row (i : Fin (q + 2)) : Fin (n + 1) := Fin.castLE (hkj.trans hjn) i
  let col (i : Fin (q + 2)) : Fin (n + 1) := ⟨start + i.val, by unfold start; omega⟩
  let C (i : Fin (q + 3)) (v : Fin (q + 2)) : ℝ :=
    if h : start + i.val = 0 then 0 else
      stripTransfer (rows ++ [w]) (row v) ⟨start + i.val - 1, by unfold start; omega⟩
  let D (i v : Fin (q + 2)) := stripTransfer rows (row v) (col i)
  let P : Fin (q + 3) → ℝ := Fin.induction (motive := fun _ ↦ ℝ) 1 (fun i u ↦ u * w (col i))
  have hP0 : P 0 = 1 := Fin.induction_zero ..
  have hPs (i : Fin (q + 2)) : P i.succ = P i.castSucc * w (col i) := Fin.induction_succ ..
  have hP (i : Fin (q + 3)) : P i ≠ 0 := by
    induction i using Fin.induction with
    | zero => exact hP0 ▸ one_ne_zero
    | succ i ih => rw [hPs]; exact mul_ne_zero ih (hw _)
  have hC (i v : Fin (q + 2)) :
      C i.succ v = stripTransfer (rows ++ [w]) (row v) (col i) := by
    have hn : start + i.succ.val ≠ 0 := by
      change start + (i.val + 1) ≠ 0
      omega
    unfold C
    rw [dite_eq_right hn]
    rfl
  have hRec (i v : Fin (q + 2)) : C i.succ v = w (col i) * (D i v + C i.castSucc v) := by
    rw [hC]
    by_cases hg : start + i.val = 0
    · have hz : col i = 0 := Fin.ext hg
      change stripTransfer (rows ++ [w]) (row v) (col i) =
        w (col i) * (stripTransfer rows (row v) (col i) + C i.castSucc v)
      rw [hz, stripTransfer_append_column_zero]
      have hzero : C i.castSucc v = 0 := by
        unfold C
        exact dite_eq_left hg
      rw [hzero, add_zero]
    · let c : Fin n := ⟨start + i.val - 1, by unfold start at *; omega⟩
      have hc : c.succ = col i := by
        apply Fin.ext
        change start + i.val - 1 + 1 = start + i.val
        omega
      rw [← hc, stripTransfer_append_column_succ]
      simp only [D, hc, C]
      rw [dite_eq_right (by exact hg)]
      rfl
  have hbig₁ (Vs : List (Fin (n + 1) → ℝ)) :
      stripFlagMinor Vs (q + 2) j = (Matrix.of (fun i v ↦ stripTransfer Vs (row v) (col i))).det := by
    rw [stripFlagMinor, dite_eq_left ⟨hkj, hjn⟩, ← Matrix.det_transpose]
    rfl
  have hbig₀ :
      stripFlagMinor (rows ++ [w]) (q + 2) (j - 1) = (Matrix.of (fun i ↦ C i.castSucc)).det := by
    by_cases he : q + 2 ≤ j - 1
    · rw [stripFlagMinor, dite_eq_left ⟨he, by omega⟩, ← Matrix.det_transpose]
      congr 1
      ext i v
      change stripTransfer (rows ++ [w]) (row v) ⟨j - 1 - (q + 2) + i.val, by omega⟩ = C i.castSucc v
      unfold C
      rw [dite_eq_right (by change start + i.val ≠ 0; unfold start; omega)]
      congr 1
      apply Fin.ext
      change j - 1 - (q + 2) + i.val = start + i.val - 1
      unfold start
      omega
    · rw [stripFlagMinor, dite_eq_right (fun h ↦ he h.1)]
      symm
      apply Matrix.det_eq_zero_of_row_eq_zero (i := 0)
      intro v
      have hz : start = 0 := by unfold start; omega
      simp [C, hz]
  have hsmall₁ (Vs : List (Fin (n + 1) → ℝ)) :
      stripFlagMinor Vs (q + 1) (j - 1) =
        (Matrix.of (fun i v : Fin (q + 1) ↦ stripTransfer Vs (row v.castSucc) (col i.castSucc))).det := by
    rw [stripFlagMinor, dite_eq_left ⟨by omega, by omega⟩, ← Matrix.det_transpose]
    congr 1
    ext i v
    change stripTransfer Vs (row v.castSucc) ⟨j - 1 - (q + 1) + i.val, by omega⟩ =
      stripTransfer Vs (row v.castSucc) (col i.castSucc)
    congr 1
    apply Fin.ext
    change j - 1 - (q + 1) + i.val = start + i.val
    unfold start
    omega
  have hsmall₂ (Vs : List (Fin (n + 1) → ℝ)) :
      stripFlagMinor Vs (q + 1) j =
        (Matrix.of (fun i v : Fin (q + 1) ↦ stripTransfer Vs (row v.castSucc) (col i.succ))).det := by
    rw [stripFlagMinor, dite_eq_left ⟨by omega, hjn⟩, ← Matrix.det_transpose]
    congr 1
    ext i v
    change stripTransfer Vs (row v.castSucc) ⟨j - (q + 1) + i.val, by omega⟩ =
      stripTransfer Vs (row v.castSucc) (col i.succ)
    congr 1
    apply Fin.ext
    change j - (q + 1) + i.val = start + (i.val + 1)
    unfold start
    omega
  have hlast : col (Fin.last (q + 1)) = ⟨j - 1, by omega⟩ := by
    apply Fin.ext
    change start + (q + 1) = j - 1
    unfold start
    omega
  have he := det_greene_rescale_window C D (fun i ↦ w (col i)) P hP hPs hRec
  dsimp only at he
  simp_rw [hC] at he
  rw [hlast] at he
  rw [hbig₁ (rows ++ [w]), hsmall₁ rows, hbig₁ rows, hsmall₁ (rows ++ [w]), hbig₀, hsmall₂ rows]
  exact he

end HalfSpaceKPZ.Polymer
