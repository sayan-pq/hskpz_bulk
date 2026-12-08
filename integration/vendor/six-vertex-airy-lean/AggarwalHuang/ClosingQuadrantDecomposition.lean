import AggarwalHuang.DysonOppositeCapCorners

/-! # The four real quadrants recover the original kernel away from the axes -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem closing_quadrant_indicator_sum (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (h₁ : z.1.re ≠ 0) (h₂ : z.2.re ≠ 0) :
    (realClosingStrip true 0 ×ˢ realClosingStrip true 0).indicator f z+
      (realClosingStrip false 0 ×ˢ realClosingStrip false 0).indicator f z+
      (oppositeClosingQuadrant true).indicator f z+
      (oppositeClosingQuadrant false).indicator f z=f z := by
  rcases lt_or_gt_of_ne h₁ with h₁|h₁ <;> rcases lt_or_gt_of_ne h₂ with h₂|h₂
  all_goals simp [realClosingStrip,oppositeClosingQuadrant,h₁.le,not_le_of_gt h₁,h₂.le,not_le_of_gt h₂]

end
end AggarwalHuang
