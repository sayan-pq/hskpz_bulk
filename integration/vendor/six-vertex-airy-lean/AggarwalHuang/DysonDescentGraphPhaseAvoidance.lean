import AggarwalHuang.VerticalGraphPole

/-! # Genuine pole avoidance between the descent graph and strict ascents -/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

theorem VerticalGraph.avoids_upper_of_re_phase_separation
    (G : VerticalGraph) (Φ : ℂ → ℂ) (c : ℝ)
    (hPhase : ∀ y : ℝ,0 < y → (Φ (G.path y)).re ≤ c)
    {z : ℂ} (hz : 0 < z.im) (hAbove : c < (Φ z).re) (y : ℝ) : G.path y ≠ z := by
  intro he
  have hy : 0 < y := by simpa only [←he,G.im_path y] using hz
  have h := hPhase y hy
  rw [he] at h
  exact hAbove.not_ge h

theorem VerticalGraph.avoids_conjugate_upper_of_re_phase_separation
    (G : VerticalGraph) (Φ : ℂ → ℂ) (c : ℝ)
    (hPhase : ∀ y : ℝ,0 < y → (Φ (G.path y)).re ≤ c)
    (hReflection : ∀ y : ℝ,G.path (-y)=conj (G.path y))
    {z : ℂ} (hz : 0 < z.im) (hAbove : c < (Φ z).re) (y : ℝ) : G.path y ≠ conj z := by
  intro he
  have h : G.path (-y)=z := by rw [hReflection y,he,Complex.conj_conj]
  exact G.avoids_upper_of_re_phase_separation Φ c hPhase hz hAbove (-y) h

end AggarwalHuang
