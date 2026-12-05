module

public import HalfSpaceKPZ.Polymer.FredholmFiniteRank

/-! # Fredholm coefficients of a kernel with two signed branches -/

public section

open Finset MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- Expanding the two choices in each column of a determinant gives a sum
over all assignments of branches to columns. -/
theorem det_sum_two_columns {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]
    (A : Bool → Matrix ι ι 𝕜) :
    (Matrix.of fun i j ↦ A true i j+A false i j).det =
      ∑ b : ι → Bool, (Matrix.of fun i j ↦ A (b j) i j).det := by
  have h (i j : ι) : A true i j+A false i j = ∑ e : Bool, A e i j :=
    (Fintype.sum_bool fun e ↦ A e i j).symm
  simp only [Matrix.det_apply',Matrix.of_apply,h,prod_univ_sum,mul_sum,Fintype.piFinset_univ]
  exact sum_comm

/-- Each mixed Fredholm term assigns a branch to every column. The sign
of the second branch can be included directly in that branch kernel. -/
theorem fredholmPlusTerm_two_branches {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (K : Bool → X → X → 𝕜) (k : ℕ)
    (hI : ∀ b : Fin k → Bool, Integrable (fun x : Fin k → X ↦
      (Matrix.of fun i j ↦ K (b j) (x i) (x j)).det) (Measure.pi fun _ ↦ μ)) :
    fredholmPlusTerm μ (fun x y ↦ K true x y+K false x y) k =
      ∑ b : Fin k → Bool, (k.factorial:𝕜)⁻¹ *
        ∫ x : Fin k → X, (Matrix.of fun i j ↦ K (b j) (x i) (x j)).det ∂(Measure.pi fun _ ↦ μ) := by
  have h (x : Fin k → X) : (Matrix.of fun i j ↦ K true (x i) (x j)+K false (x i) (x j)).det =
      ∑ b : Fin k → Bool, (Matrix.of fun i j ↦ K (b j) (x i) (x j)).det :=
    det_sum_two_columns (fun e ↦ Matrix.of fun i j ↦ K e (x i) (x j))
  unfold fredholmPlusTerm
  simp_rw [h]
  rw [integral_finsetSum _ fun b _ ↦ hI b,mul_sum]

/-- Subtracting the entire first-branch coefficient leaves precisely the
assignments with a second-branch column. -/
theorem fredholmPlusTerm_two_branches_sub_first {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (K : Bool → X → X → 𝕜) (k : ℕ)
    (hI : ∀ b : Fin k → Bool, Integrable (fun x : Fin k → X ↦
      (Matrix.of fun i j ↦ K (b j) (x i) (x j)).det) (Measure.pi fun _ ↦ μ)) :
    fredholmPlusTerm μ (fun x y ↦ K true x y+K false x y) k - fredholmPlusTerm μ (K true) k =
      ∑ b ∈ univ.erase (fun _ : Fin k ↦ true), (k.factorial:𝕜)⁻¹ *
        ∫ x : Fin k → X, (Matrix.of fun i j ↦ K (b j) (x i) (x j)).det ∂(Measure.pi fun _ ↦ μ) := by
  rw [fredholmPlusTerm_two_branches μ K k hI,← sum_erase_add _ _ (mem_univ (fun _ : Fin k ↦ true))]
  simp only [fredholmPlusTerm,add_sub_cancel_right]

end HalfSpaceKPZ.Polymer
