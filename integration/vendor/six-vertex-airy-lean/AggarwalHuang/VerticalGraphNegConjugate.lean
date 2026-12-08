import AggarwalHuang.VerticalGraphPole

/-! # Reflection of a vertical graph across the imaginary axis -/

namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

def VerticalGraph.negConj (G : VerticalGraph) : VerticalGraph where
  path := fun y => -conj (G.path y)
  velocity := fun y => -conj (G.velocity y)
  continuous_path := (Complex.continuous_conj.comp G.continuous_path).neg
  im_path := fun y => by simp only [Complex.neg_im,Complex.conj_im,neg_neg,G.im_path]
  hasDerivWithinAt_path := fun y => by
    have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt y
      (G.hasDerivWithinAt_path y)
    exact h.neg
  intervalIntegrable_velocity := fun a b => by
    rw [intervalIntegrable_iff] at *
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp
      ((intervalIntegrable_iff).mp (G.intervalIntegrable_velocity a b))).neg

@[simp] theorem VerticalGraph.negConj_path (G : VerticalGraph) (y : ℝ) :
    G.negConj.path y = -conj (G.path y) := rfl

@[simp] theorem VerticalGraph.negConj_velocity (G : VerticalGraph) (y : ℝ) :
    G.negConj.velocity y = -conj (G.velocity y) := rfl

theorem VerticalGraph.negConj_real_bound (G : VerticalGraph) {B : ℝ}
    (hB : ∀ y, |(G.path y).re| ≤ B) : ∀ y, |(G.negConj.path y).re| ≤ B := by
  intro y
  simpa only [G.negConj_path,Complex.neg_re,Complex.conj_re,abs_neg] using hB y

theorem VerticalGraph.negConj_velocity_aestronglyMeasurable (G : VerticalGraph)
    (hV : AEStronglyMeasurable G.velocity volume) :
    AEStronglyMeasurable G.negConj.velocity volume := by
  exact (Complex.continuous_conj.comp_aestronglyMeasurable hV).neg

theorem VerticalGraph.negConj_velocity_bound (G : VerticalGraph) {M : ℝ}
    (hM : ∀ y, ‖G.velocity y‖ ≤ M) : ∀ y, ‖G.negConj.velocity y‖ ≤ M := by
  intro y
  simpa only [G.negConj_velocity,norm_neg,Complex.norm_conj] using hM y

theorem VerticalGraph.negConj_separated (G : VerticalGraph) {z : ℂ}
    (hz : (G.path z.im).re ≠ z.re) :
    (G.negConj.path (-conj z).im).re ≠ (-conj z).re := by
  simpa only [G.negConj_path,Complex.neg_im,Complex.conj_im,neg_neg,
    Complex.neg_re,Complex.conj_re] using (neg_injective.ne hz)

end
end AggarwalHuang
