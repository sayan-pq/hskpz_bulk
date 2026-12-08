import AggarwalHuang.VerticalGraphNegConjugate
import AggarwalHuang.DysonGraphCountExtension
import AggarwalHuang.DysonNegConjugateGaussian

/-! # Source reflection of the actual graph count integral -/

namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem dysonGraphCountIntegrand_eq_integral_gaussian_ratio {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph)
    {B M : ℝ} (hB : ∀ y, |(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y, ‖G.velocity y‖ ≤ M) {z : ℂ}
    (hz : (G.path z.im).re ≠ z.re) :
    dysonGraphCountIntegrand x t E G z =
      ∫ y : ℝ, G.velocity y *
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (G.path y) /
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z) /
        (G.path y-z)^2 := by
  dsimp only [dysonGraphCountIntegrand]
  rw [← integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole G hB hVel hM
    (dysonStartingPolynomial x) ht E z hz,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by simp only [div_eq_mul_inv]; ring

theorem dysonGraphCountIntegrand_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph)
    {B M : ℝ} (hB : ∀ y, |(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y, ‖G.velocity y‖ ≤ M) {z : ℂ}
    (hz : (G.path z.im).re ≠ z.re) :
    dysonGraphCountIntegrand (fun i => -x i) t (-E) G.negConj (-conj z) =
      -conj (dysonGraphCountIntegrand x t E G z) := by
  rw [dysonGraphCountIntegrand_eq_integral_gaussian_ratio (fun i => -x i) ht (-E)
    G.negConj (G.negConj_real_bound hB) (G.negConj_velocity_aestronglyMeasurable hVel)
    (G.negConj_velocity_bound hM) (G.negConj_separated hz),
    dysonGraphCountIntegrand_eq_integral_gaussian_ratio x ht E G hB hVel hM hz,
    ← integral_conj,← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    simp only [G.negConj_path,G.negConj_velocity,
      gaussian_ratio_neg_conj_source,map_div₀,map_mul,map_pow,map_sub]
    have hD : -conj (G.path y)- -conj z = -conj (G.path y-z) := by
      simp only [map_sub]; ring
    rw [hD,neg_sq]
    simp only [map_sub,neg_mul,neg_div]

end
end AggarwalHuang
