module

public import HalfSpaceKPZ.Polymer.KPZScaledDyadicTentForce
public import HalfSpaceKPZ.Probability.DyadicMidpointModulus

/-! # Exact dyadic readouts in the physical spatial coordinate -/

noncomputable section
public section

open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The abstract dyadic chord defect is exactly the physical midpoint departure
in the corresponding resampling window. -/
theorem abs_dyadicMidpointChordDefect_affine_eq
    (p : ℕ → C(ℝ,ℝ)) (m : ℕ) (a : ℝ) (L : ℝ≥0) (n k : ℕ) :
    |dyadicMidpointChordDefect (fun x ↦ p m (a+(L:ℝ)*x)) n (k:ℤ)| =
      let x := kpzDyadicCellStart a L n k
      let d := L/(2:ℝ≥0)^n
      |p m (x+((d/2:ℝ≥0):ℝ))-(p m x+p m (x+(d:ℝ)))/2| := by
  dsimp only [kpzDyadicCellStart]
  unfold dyadicMidpointChordDefect dyadicGridPoint
  push_cast
  have h₀ : a+(L:ℝ)*((k:ℝ)/2^n) = a+(k:ℝ)*((L:ℝ)/2^n) := by ring
  have h₁ : a+(L:ℝ)*(((k:ℝ)+1)/2^n) = a+(k:ℝ)*((L:ℝ)/2^n)+(L:ℝ)/2^n := by ring
  have h₂ : a+(L:ℝ)*((2*(k:ℝ)+1)/2^(n+1)) =
      a+(k:ℝ)*((L:ℝ)/2^n)+((L:ℝ)/2^n)/2 := by
    rw [pow_succ]
    ring
  rw [h₀,h₁,h₂]

end HalfSpaceKPZ.Polymer
