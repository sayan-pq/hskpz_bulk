import AggarwalHuang.ReflectedVerticalGraph

/-! # Symmetry and measurability of a genuine reflected height graph -/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem reflectedUpperHeightPath_neg_eq_conj (P : ℝ → ℂ) (hReal : (P 0).im=0) (y : ℝ) :
    reflectedUpperHeightPath P (-y)=conj (reflectedUpperHeightPath P y) := by
  rcases lt_trichotomy y 0 with hNeg|he|hPos
  · rw [reflectedUpperHeightPath_nonneg P (neg_nonneg.mpr hNeg.le),
      reflectedUpperHeightPath_neg P hNeg]
    exact (star_star (P (-y))).symm
  · subst y
    simp only [neg_zero,reflectedUpperHeightPath_nonneg P le_rfl]
    apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im,hReal,neg_zero]
  · rw [reflectedUpperHeightPath_neg P (neg_neg_of_pos hPos),
      reflectedUpperHeightPath_nonneg P hPos.le,neg_neg]

theorem measurable_reflectedUpperHeightVelocity (V : ℝ → ℂ) (hV : Measurable V) :
    Measurable (reflectedUpperHeightVelocity V) := by
  unfold reflectedUpperHeightVelocity
  exact Measurable.ite measurableSet_Ici hV
    ((Complex.continuous_conj.measurable.comp (hV.comp measurable_neg)).neg)

end
end AggarwalHuang
