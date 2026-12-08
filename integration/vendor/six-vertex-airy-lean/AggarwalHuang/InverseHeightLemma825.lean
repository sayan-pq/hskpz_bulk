import AggarwalHuang.ThinRectangleExponentialBudget
import AggarwalHuang.InverseHeightAdmissibility

/-!
# The exponential inverse-height comparison in Lemma 8.25
-/

namespace AggarwalHuang

open MeasureTheory Set

noncomputable section

theorem inverseHeightEquation_comparison_lemma825 {ε B r : ℝ}
    (hε : 0 < ε) (hB : 0 < B) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L : ℝ}, 0 < L → ∀ {F G : ℝ × ℝ → ℝ},
      ContinuousOn F (closedThinRectangle L) → ContinuousOn G (closedThinRectangle L) →
      ContDiffOn ℝ 2 F (thinRectangle L) → ContDiffOn ℝ 2 G (thinRectangle L) →
      (∀ p ∈ thinRectangle L, SatisfiesInverseHeightEquation F p) →
      (∀ p ∈ thinRectangle L, SatisfiesInverseHeightEquation G p) →
      (∀ᵐ p ∂volume.restrict (thinRectangle L), ε < -inverseHeightPartialY F p) →
      (∀ᵐ p ∂volume.restrict (thinRectangle L), ε < -inverseHeightPartialY G p) →
      (∀ p ∈ thinRectangle L, |inverseHeightSecondY G p| ≤ B) →
      (∀ p ∈ closedThinRectangle L, |F p| ≤ B) →
      (∀ p ∈ closedThinRectangle L, |G p| ≤ B) →
      (∀ p ∈ closedThinRectangle L, p.1 = 0 ∨ p.1 = L⁻¹ → F p = G p) →
      ∀ p ∈ closedThinRectangle L, r-1 ≤ p.2 → p.2 ≤ 1-r →
        |F p-G p| ≤ c⁻¹*Real.exp (-c*L^(1/8:ℝ)) := by
  obtain ⟨c,hc,hCompare⟩ := exists_inverseHeightEquation_thinRectangle_comparison hε hB hr
  refine ⟨c,hc,fun {L} hL {F G} hF hG hF₂ hG₂ hFEq hGEq hFy hGy hGyy hFB hGB hSides => ?_⟩
  have hOpen : IsOpen (thinRectangle L) := isOpen_Ioo.prod isOpen_Ioo
  exact hCompare hL hF hG hF₂ hG₂ hFEq hGEq
    (inverseHeight_slope_lower_of_ae_admissible hOpen hF₂ hFy)
    (inverseHeight_slope_lower_of_ae_admissible hOpen hG₂ hGy) hGyy hFB hGB hSides

end

end AggarwalHuang
