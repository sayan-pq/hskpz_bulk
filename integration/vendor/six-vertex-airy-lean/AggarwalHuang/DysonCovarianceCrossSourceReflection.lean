import AggarwalHuang.DysonCovarianceCrossResidueAlgebra
import AggarwalHuang.DysonNegConjugateGaussian
import AggarwalHuang.VerticalGraphNegConjugate

/-! # Source reflection exchanges the actual covariance cross kernels -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem gaussianTwoPoleGraphIntegral_swap (G : VerticalGraph) (p : Polynomial ℂ)
    (t E : ℝ) (z₁ z₂ : ℂ) :
    gaussianTwoPoleGraphIntegral G p t E z₂ z₁=gaussianTwoPoleGraphIntegral G p t E z₁ z₂ := by
  unfold gaussianTwoPoleGraphIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [mul_comm (G.path y-z₂) (G.path y-z₁)]

theorem gaussianTwoPoleResidueDifference_swap (G : VerticalGraph) (p : Polynomial ℂ)
    (t E c : ℝ) (z₁ z₂ : ℂ) :
    gaussianTwoPoleResidueDifference G p t E c z₂ z₁=
      gaussianTwoPoleResidueDifference G p t E c z₁ z₂ := by
  unfold gaussianTwoPoleResidueDifference
  rw [show z₂-z₁= -(z₁-z₂) by ring,
    show gaussianVerticalGraphPoleResidue G p t E c z₂-gaussianVerticalGraphPoleResidue G p t E c z₁=
      -(gaussianVerticalGraphPoleResidue G p t E c z₁-gaussianVerticalGraphPoleResidue G p t E c z₂) by ring,
    neg_div_neg_eq]

theorem gaussianTwoPoleGraphIntegral_neg_conj_source {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t E : ℝ) (z₁ z₂ : ℂ) :
    gaussianTwoPoleGraphIntegral G.negConj (dysonStartingPolynomial (fun i => -x i)) t (-E)
      (-conj z₁) (-conj z₂)=
      -((-1:ℂ)^n)*conj (gaussianTwoPoleGraphIntegral G (dysonStartingPolynomial x) t E z₁ z₂) := by
  unfold gaussianTwoPoleGraphIntegral
  rw [←integral_conj,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    simp only [G.negConj_path,G.negConj_velocity,gaussianInverseHeatIntegrand_neg_conj_source,
      map_mul,map_div₀,map_sub]
    have hD₁ : -conj (G.path y)- -conj z₁= -conj (G.path y-z₁) := by simp only [map_sub];ring
    have hD₂ : -conj (G.path y)- -conj z₂= -conj (G.path y-z₂) := by simp only [map_sub];ring
    rw [hD₁,hD₂]
    simp only [map_sub,neg_mul_neg,div_eq_mul_inv]
    ring

theorem gaussianVerticalGraphPoleResidue_neg_conj_source {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t E c : ℝ) (z : ℂ)
    (hG : (G.path z.im).re ≠ z.re) (hc : c ≠ z.re) :
    gaussianVerticalGraphPoleResidue G.negConj (dysonStartingPolynomial (fun i => -x i)) t (-E) (-c) (-conj z)=
      (-1:ℂ)^n*conj (gaussianVerticalGraphPoleResidue G (dysonStartingPolynomial x) t E c z) := by
  have hCut : (G.negConj.path (-conj z).im).re < (-conj z).re ↔ ¬(G.path z.im).re < z.re := by
    simp only [G.negConj_path,Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re]
    constructor
    · intro h
      linarith only [h]
    · intro h
      exact neg_lt_neg (lt_of_le_of_ne (not_lt.mp h) hG.symm)
  have hLine : -c < (-conj z).re ↔ ¬c < z.re := by
    simp only [Complex.neg_re,Complex.conj_re]
    constructor
    · intro h
      linarith only [h]
    · intro h
      exact neg_lt_neg (lt_of_le_of_ne (not_lt.mp h) hc.symm)
  unfold gaussianVerticalGraphPoleResidue
  rw [gaussianInverseHeatIntegrand_neg_conj_source]
  simp only [hCut,hLine]
  by_cases h₁ : (G.path z.im).re < z.re <;> by_cases h₂ : c < z.re
  all_goals simp only [h₁,h₂,not_true_eq_false,not_false_eq_true,if_true,if_false,
    map_mul,map_sub,map_one,map_zero,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  all_goals ring

theorem gaussianTwoPoleResidueDifference_neg_conj_source {n : ℕ} (x : Fin n → ℝ)
    (G : VerticalGraph) (t E c : ℝ) (z₁ z₂ : ℂ)
    (hG₁ : (G.path z₁.im).re ≠ z₁.re) (hG₂ : (G.path z₂.im).re ≠ z₂.re)
    (hc₁ : c ≠ z₁.re) (hc₂ : c ≠ z₂.re) :
    gaussianTwoPoleResidueDifference G.negConj (dysonStartingPolynomial (fun i => -x i)) t (-E) (-c)
      (-conj z₁) (-conj z₂)=
      -((-1:ℂ)^n)*conj (gaussianTwoPoleResidueDifference G (dysonStartingPolynomial x) t E c z₁ z₂) := by
  unfold gaussianTwoPoleResidueDifference
  rw [gaussianVerticalGraphPoleResidue_neg_conj_source x G t E c z₁ hG₁ hc₁,
    gaussianVerticalGraphPoleResidue_neg_conj_source x G t E c z₂ hG₂ hc₂]
  simp only [map_div₀,map_sub]
  rw [show -conj z₁- -conj z₂= -(conj z₁-conj z₂) by ring,div_neg]
  ring

theorem dysonCovarianceGraphResidueCrossOuterKernel_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR : ℝ) (z₁ z₂ : ℂ)
    (hA₁ : (GA.path z₁.im).re ≠ z₁.re) (hA₂ : (GA.path z₂.im).re ≠ z₂.re)
    (hR₁ : cR ≠ z₁.re) (hR₂ : cR ≠ z₂.re) :
    dysonCovarianceGraphResidueCrossOuterKernel (fun i => -x i) GB.negConj GA.negConj
      t (-b) (-a) (-cR) (-conj z₂) (-conj z₁)=
      conj (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z₁ z₂) := by
  unfold dysonCovarianceGraphResidueCrossOuterKernel dysonCovarianceResidueGraphCrossOuterKernel
  rw [gaussianInverseHeatIntegrand_neg_conj_source,gaussianInverseHeatIntegrand_neg_conj_source,
    gaussianTwoPoleGraphIntegral_neg_conj_source,
    gaussianTwoPoleResidueDifference_neg_conj_source x GA t a cR z₂ z₁ hA₂ hA₁ hR₂ hR₁,
    gaussianTwoPoleGraphIntegral_swap GB,gaussianTwoPoleResidueDifference_swap GA]
  simp only [map_mul,map_pow,map_inv₀,Complex.conj_ofReal,mul_inv_rev]
  let s := (-1:ℂ)^n
  have hs : s ≠ 0 := pow_ne_zero n (by norm_num : (-1:ℂ) ≠ 0)
  calc
    _ = (s⁻¹*s)*(s⁻¹*s)*conj
      (((t:ℂ)^2*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹)*
        gaussianTwoPoleResidueDifference GA (dysonStartingPolynomial x) t a cR z₁ z₂*
        gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b z₁ z₂) := by
      simp only [s,map_mul,map_pow,map_inv₀,Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [inv_mul_cancel₀ hs]
      simp only [one_mul,map_mul,map_pow,map_inv₀,Complex.conj_ofReal]

end
end AggarwalHuang
