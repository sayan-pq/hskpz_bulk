module

public import HalfSpaceKPZ.Polymer.WhittakerGiventalCoercivity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Adjacent-rank Givental weights and Toda differential coefficients -/

noncomputable section
public section

open Real Finset

namespace HalfSpaceKPZ.Polymer

/-- The two edges incident to a coordinate of the lower row. -/
@[expose] def oyGiventalEdgeA {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  exp (y i-x i.castSucc)

@[expose] def oyGiventalEdgeB {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  exp (x i.succ-y i)

/-- The real, zero-drift Givental link in logarithmic coordinates. -/
@[expose] def oyGiventalRankLink {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  exp (-whittakerGiventalLogEnergy x y)

theorem ofReal_oyGiventalRankLink_eq_whittaker {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    (oyGiventalRankLink x y : ℂ) = whittakerGiventalLink 0 (fun i ↦ exp (x i)) (fun i ↦ exp (y i)) := by
  rw [whittakerGiventalLink_exp_eq,oyGiventalRankLink,Complex.ofReal_exp]
  simp

/-- The Toda killing potential on one consecutive row. -/
@[expose] def oyTodaRowPotential {n : ℕ} (x : Fin (n+1) → ℝ) : ℝ :=
  ∑ i : Fin n, exp (x i.succ-x i.castSucc)

/-- Insertion transports an amount `A_i` from coordinate `i+1` to
coordinate `i` in the upper row. -/
@[expose] def oyGiventalInsertionDrift {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (i : Fin (n+1)) : ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (oyGiventalEdgeA x y) 0 i-
    Fin.cons (α := fun _ ↦ ℝ) 0 (oyGiventalEdgeA x y) i

/-- Logarithmic derivative coefficients of the upper and lower rows. -/
@[expose] def oyGiventalUpperGradient {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (i : Fin (n+1)) : ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (oyGiventalEdgeA x y) 0 i-
    Fin.cons (α := fun _ ↦ ℝ) 0 (oyGiventalEdgeB x y) i

@[expose] def oyGiventalLowerGradient {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (i : Fin n) : ℝ := oyGiventalEdgeB x y i-oyGiventalEdgeA x y i

/-- The Laplacian of the rank link in the upper and lower row,
respectively, in explicit adjacent-edge form. -/
@[expose] def oyGiventalUpperLaplacian {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ((∑ i, (oyGiventalUpperGradient x y i)^2)-whittakerGiventalLogEnergy x y)*oyGiventalRankLink x y

@[expose] def oyGiventalLowerLaplacian {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ((∑ i, (oyGiventalLowerGradient x y i)^2)-whittakerGiventalLogEnergy x y)*oyGiventalRankLink x y

end HalfSpaceKPZ.Polymer
