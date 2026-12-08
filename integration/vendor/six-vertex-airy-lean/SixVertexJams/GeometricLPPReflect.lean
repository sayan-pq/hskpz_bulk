import SixVertexJams.GeometricLPPPath

/-!
# Reversing all entrance paths at their common terminal vertex
-/

namespace SixVertexJams.GeometricLPP

private theorem interiorHeight_right (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    interiorHeight w i j + w (i + 1) j ≤ interiorHeight w (i + 1) j := by
  cases j with
  | zero => rw [interiorHeight]
  | succ j =>
    rw [interiorHeight]
    exact Nat.add_le_add_right (le_max_right _ _) _

private theorem interiorHeight_up (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    interiorHeight w i j + w i (j + 1) ≤ interiorHeight w i (j + 1) := by
  cases i with
  | zero => rw [interiorHeight]
  | succ i =>
    rw [interiorHeight]
    exact Nat.add_le_add_right (le_max_left _ _) _

private theorem latticePathWeight_le_interiorHeight (w : ℤ → ℤ → ℕ) (p : List Bool) :
    latticePathWeight w 0 0 p ≤
      interiorHeight (fun i j => w i j) (p.count false) (p.count true) := by
  induction p using List.reverseRecOn with
  | nil => simp [latticePathWeight, interiorHeight]
  | append_singleton p b ih =>
    cases b
    · simp only [latticePathWeight_append_false, zero_add, List.count_append,
        List.count_singleton, Bool.false_beq, Bool.not_true, Bool.not_false, ↓reduceIte, add_zero]
      exact (Nat.add_le_add_right ih _).trans (interiorHeight_right _ _ _)
    · simp only [latticePathWeight_append_true, zero_add, List.count_append,
        List.count_singleton, Bool.true_beq, ↓reduceIte, add_zero]
      exact (Nat.add_le_add_right ih _).trans (interiorHeight_up _ _ _)

private theorem extend_interiorHeight_path_right (w : ℤ → ℤ → ℕ) (i j : ℕ) (p : List Bool)
    (hp : p ∈ monotonePaths i j)
    (hP : latticePathWeight w 0 0 p = interiorHeight (fun a b => w a b) i j) :
    (p ++ [false]) ∈ monotonePaths (i + 1) j ∧
      latticePathWeight w 0 0 (p ++ [false]) =
        interiorHeight (fun a b => w a b) i j + w ((i : ℤ) + 1) j := by
  obtain ⟨h₁, h₂⟩ := (mem_monotonePaths _ _ _).mp hp
  refine ⟨?_, ?_⟩
  · simp [List.count_append, h₁, h₂]
  · rw [latticePathWeight_append_false, hP, h₁, h₂, zero_add, zero_add]

private theorem extend_interiorHeight_path_up (w : ℤ → ℤ → ℕ) (i j : ℕ) (p : List Bool)
    (hp : p ∈ monotonePaths i j)
    (hP : latticePathWeight w 0 0 p = interiorHeight (fun a b => w a b) i j) :
    (p ++ [true]) ∈ monotonePaths i (j + 1) ∧
      latticePathWeight w 0 0 (p ++ [true]) =
        interiorHeight (fun a b => w a b) i j + w i ((j : ℤ) + 1) := by
  obtain ⟨h₁, h₂⟩ := (mem_monotonePaths _ _ _).mp hp
  refine ⟨?_, ?_⟩
  · simp [List.count_append, h₁, h₂]
  · rw [latticePathWeight_append_true, hP, h₁, h₂, zero_add, zero_add]

private theorem exists_path_interiorHeight (w : ℤ → ℤ → ℕ) (i j : ℕ) :
    ∃ p ∈ monotonePaths i j, latticePathWeight w 0 0 p = interiorHeight (fun a b => w a b) i j := by
  match i, j with
  | 0, 0 => exact ⟨[], by simp, by simp [latticePathWeight, interiorHeight]⟩
  | i + 1, 0 =>
    obtain ⟨p, hp, hP⟩ := exists_path_interiorHeight w i 0
    obtain ⟨h1, h2⟩ := extend_interiorHeight_path_right w i 0 p hp hP
    exact ⟨p ++ [false], h1, by rw [h2, interiorHeight]; rfl⟩
  | 0, j + 1 =>
    obtain ⟨p, hp, hP⟩ := exists_path_interiorHeight w 0 j
    obtain ⟨h1, h2⟩ := extend_interiorHeight_path_up w 0 j p hp hP
    exact ⟨p ++ [true], h1, by rw [h2, interiorHeight]; rfl⟩
  | i + 1, j + 1 =>
    let I := interiorHeight (fun a b => w a b)
    rcases le_total (I (i + 1) j) (I i (j + 1)) with h | h
    · obtain ⟨p, hp, hP⟩ := exists_path_interiorHeight w i (j + 1)
      obtain ⟨h1, h2⟩ := extend_interiorHeight_path_right w i (j + 1) p hp hP
      refine ⟨p ++ [false], h1, ?_⟩
      change latticePathWeight w 0 0 (p ++ [false]) = I (i + 1) (j + 1)
      have He : I (i + 1) (j + 1) = I i (j + 1) + w ((i : ℤ) + 1) ((j : ℤ) + 1) := by
        dsimp only [I]
        rw [interiorHeight, max_eq_right h]
        rfl
      exact h2.trans He.symm
    · obtain ⟨p, hp, hP⟩ := exists_path_interiorHeight w (i + 1) j
      obtain ⟨h1, h2⟩ := extend_interiorHeight_path_up w (i + 1) j p hp hP
      refine ⟨p ++ [true], h1, ?_⟩
      change latticePathWeight w 0 0 (p ++ [true]) = I (i + 1) (j + 1)
      have He : I (i + 1) (j + 1) = I (i + 1) j + w ((i : ℤ) + 1) ((j : ℤ) + 1) := by
        dsimp only [I]
        rw [interiorHeight, max_eq_left h]
        rfl
      exact h2.trans He.symm
termination_by i + j

theorem interiorHeight_eq_sup_latticePathWeight (w : ℤ → ℤ → ℕ) (i j : ℕ) :
    interiorHeight (fun a b => w a b) i j =
      (monotonePaths i j).sup (latticePathWeight w 0 0) := by
  apply le_antisymm
  · obtain ⟨p, hp, hP⟩ := exists_path_interiorHeight w i j
    rw [← hP]
    exact Finset.le_sup hp
  · apply Finset.sup_le
    intro p hp
    obtain ⟨h₁, h₂⟩ := (mem_monotonePaths _ _ _).mp hp
    simpa only [h₁, h₂] using latticePathWeight_le_interiorHeight w p

theorem interiorHeight_reflect (w : ℤ → ℤ → ℕ) (i j : ℕ) :
    interiorHeight (fun a b => reflectGridWeight w i j a b) i j =
      interiorHeight (fun a b => w a b) i j := by
  rw [interiorHeight_eq_sup_latticePathWeight, interiorHeight_eq_sup_latticePathWeight]
  have h (p : List Bool) (hp : p ∈ monotonePaths i j) :
      latticePathWeight (reflectGridWeight w i j) 0 0 p.reverse = latticePathWeight w 0 0 p := by
    obtain ⟨h₁, h₂⟩ := (mem_monotonePaths _ _ _).mp hp
    rw [latticePathWeight_reflect, h₁, h₂, sub_zero, sub_zero, sub_self, sub_self]
  apply le_antisymm <;> apply Finset.sup_le
  · intro p hp
    have hr := h p.reverse (reverse_mem_monotonePaths hp)
    rw [List.reverse_reverse] at hr
    rw [hr]
    exact Finset.le_sup (reverse_mem_monotonePaths hp)
  · intro p hp
    rw [← h p hp]
    exact Finset.le_sup (reverse_mem_monotonePaths hp)

end SixVertexJams.GeometricLPP
