import SixVertexJams.GeometricLPPEntrance
import Mathlib.Data.List.Permutation

/-!
# Inclusive path weights and reflection

Horizontal steps are encoded by `false` and vertical steps by `true`.
Using integer coordinates allows reflection at an arbitrary endpoint.
-/

namespace SixVertexJams.GeometricLPP

/-- The sum of visited vertex weights, including both endpoints. -/
def latticePathWeight (w : ℤ → ℤ → ℕ) : ℤ → ℤ → List Bool → ℕ
  | x, y, [] => w x y
  | x, y, false :: p => w x y + latticePathWeight w (x + 1) y p
  | x, y, true :: p => w x y + latticePathWeight w x (y + 1) p

theorem latticePathWeight_append_false (w : ℤ → ℤ → ℕ) (p : List Bool) (x y : ℤ) :
    latticePathWeight w x y (p ++ [false]) =
      latticePathWeight w x y p + w (x + (p.count false : ℤ) + 1) (y + (p.count true : ℤ)) := by
  induction p generalizing x y with
  | nil => simp [latticePathWeight]
  | cons b p ih =>
    cases b
    · simp only [List.cons_append, latticePathWeight, ih, List.count_cons, beq_self_eq_true,
        Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [Nat.add_assoc]
      congr 3 <;> omega
    · simp only [List.cons_append, latticePathWeight, ih, List.count_cons, beq_self_eq_true,
        Bool.true_beq, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [Nat.add_assoc]
      congr 3 <;> omega

theorem latticePathWeight_append_true (w : ℤ → ℤ → ℕ) (p : List Bool) (x y : ℤ) :
    latticePathWeight w x y (p ++ [true]) =
      latticePathWeight w x y p + w (x + (p.count false : ℤ)) (y + (p.count true : ℤ) + 1) := by
  induction p generalizing x y with
  | nil => simp [latticePathWeight]
  | cons b p ih =>
    cases b
    · simp only [List.cons_append, latticePathWeight, ih, List.count_cons, beq_self_eq_true,
        Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [Nat.add_assoc]
      congr 3 <;> omega
    · simp only [List.cons_append, latticePathWeight, ih, List.count_cons, beq_self_eq_true,
        Bool.true_beq, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [Nat.add_assoc]
      congr 3 <;> omega

def reflectGridWeight (w : ℤ → ℤ → ℕ) (m n : ℤ) : ℤ → ℤ → ℕ :=
  fun x y => w (m - x) (n - y)

theorem latticePathWeight_reflect (w : ℤ → ℤ → ℕ) (m n x y : ℤ) (p : List Bool) :
    latticePathWeight (reflectGridWeight w m n) x y p.reverse =
      latticePathWeight w (m - x - (p.count false : ℤ)) (n - y - (p.count true : ℤ)) p := by
  induction p generalizing x y with
  | nil => simp [latticePathWeight, reflectGridWeight]
  | cons b p ih =>
    cases b
    · rw [List.reverse_cons, latticePathWeight_append_false, ih]
      simp only [latticePathWeight, List.count_reverse, List.count_cons, beq_self_eq_true,
        Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, reflectGridWeight]
      rw [Nat.add_comm]
      congr 2 <;> omega
    · rw [List.reverse_cons, latticePathWeight_append_true, ih]
      simp only [latticePathWeight, List.count_reverse, List.count_cons, beq_self_eq_true,
        Bool.true_beq, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, reflectGridWeight]
      rw [Nat.add_comm]
      congr 2 <;> omega

/-- The finite collection of all monotone routes with the requested displacements. -/
def monotonePaths (m n : ℕ) : Finset (List Bool) :=
  ((List.replicate m false ++ List.replicate n true).permutations).toFinset

@[simp] theorem mem_monotonePaths (m n : ℕ) (p : List Bool) :
    p ∈ monotonePaths m n ↔ p.count false = m ∧ p.count true = n := by
  simp only [monotonePaths, List.mem_toFinset, List.mem_permutations, List.perm_iff_count]
  constructor
  · intro h
    exact ⟨by simpa [List.count_replicate] using h false, by simpa [List.count_replicate] using h true⟩
  · rintro ⟨hf, ht⟩ b
    cases b <;> simp [hf, ht, List.count_replicate]

theorem monotonePaths_nonempty (m n : ℕ) : (monotonePaths m n).Nonempty := by
  refine ⟨List.replicate m false ++ List.replicate n true, ?_⟩
  simp [List.count_replicate]

theorem reverse_mem_monotonePaths {m n : ℕ} {p : List Bool} (hp : p ∈ monotonePaths m n) :
    p.reverse ∈ monotonePaths m n := by
  simpa only [mem_monotonePaths, List.count_reverse] using hp

end SixVertexJams.GeometricLPP
