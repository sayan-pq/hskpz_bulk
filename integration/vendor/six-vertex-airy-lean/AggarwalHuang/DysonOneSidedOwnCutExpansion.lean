import AggarwalHuang.DysonNativeOneSidedFarCrossExpansion

/-! # Replacing only the core's foreign cut retains one explicit discrepancy term -/
namespace AggarwalHuang
open Complex Set
noncomputable section

def dysonOneSidedFarOwnCutCrossExpansion {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b : ℝ) (first left : Bool) (z₁ z₂ : ℂ) : ℂ :=
  let C := (2*Real.pi*I:ℂ)*(t:ℂ)^2
  let Ra := dysonRationalGraphCrossKernel x t a GA z₁ z₂
  let Ea := dysonExponentialGraphCrossKernel x t a b GA z₂ z₁
  let Rb := dysonRationalGraphCrossKernel x t b GB z₂ z₁
  let Eb := dysonExponentialGraphCrossKernel x t b a GB z₁ z₂
  let χ := if first then verticalGraphCutValue GA z₂ else verticalGraphCutValue GB z₁
  if left then -C*(Ra+Ea)+C*χ*(if first then Rb+Ea else Ra+Eb)
  else C*(Rb+Eb)-C*(1-χ)*(if first then Rb+Ea else Eb+Ra)

def dysonOneSidedFarCoreCutDiscrepancy {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b : ℝ) (first : Bool) (z₁ z₂ : ℂ) : ℂ :=
  (2*Real.pi*I:ℂ)*(t:ℂ)^2*(if first then
    dysonExponentialGraphCrossKernel x t a b GA z₂ z₁*(verticalGraphCutValue GB z₂-verticalGraphCutValue GA z₂)
    else dysonExponentialGraphCrossKernel x t b a GB z₁ z₂*(verticalGraphCutValue GA z₁-verticalGraphCutValue GB z₁))

theorem dysonOneSidedFarCrossExpansion_eq_own_cut_add_discrepancy {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b : ℝ) (first left : Bool) (z₁ z₂ : ℂ) :
    dysonOneSidedFarCrossExpansion x GA GB t a b first left z₁ z₂=
      dysonOneSidedFarOwnCutCrossExpansion x GA GB t a b first left z₁ z₂+
        dysonOneSidedFarCoreCutDiscrepancy x GA GB t a b first z₁ z₂ := by
  cases first <;> cases left <;>
    dsimp only [dysonOneSidedFarCrossExpansion,dysonOneSidedFarOwnCutCrossExpansion,
      dysonOneSidedFarCoreCutDiscrepancy,Bool.false_eq_true] <;>
    simp only [Bool.false_eq_true,↓reduceIte] <;> ring

end
end AggarwalHuang
