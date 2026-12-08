import AggarwalHuang.DysonCountPhaseFactor
import AggarwalHuang.DysonPairDescentGraph

/-!
# Conjugation identities for the actual finite Dyson count integrand
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

theorem gaussianInverseHeatIntegrand_dyson_conj {n : ℕ} (x : Fin n → ℝ) (t y : ℝ) (w : ℂ) :
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y (conj w) =
      conj (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y w) := by
  simp only [gaussianInverseHeatIntegrand,dysonStartingPolynomial,Lagrange.eval_nodal,
    map_mul,map_prod,map_sub,Complex.conj_ofReal,map_pow,map_div₀,← Complex.exp_conj]

theorem dysonPhaseDeriv_conj {n : ℕ} (x : Fin n → ℝ) (t y : ℝ) (w : ℂ) :
    (conj w-(y:ℂ))/(t:ℂ)+∑ i, (conj w-(x i:ℂ))⁻¹ =
      conj ((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹) := by
  simp only [map_add,map_div₀,map_sub,Complex.conj_ofReal,map_sum,map_inv₀]

theorem deriv_gaussianInverseHeatIntegrand_eq_mul_phaseDeriv {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (y : ℝ) (w : ℂ)
    (hw : ∀ i, w-(x i:ℂ) ∈ Complex.slitPlane) :
    deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y) w =
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y w*
        ((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
  have hD := deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv x ht y w hw
  have hF : F w ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t y w
    (fun i => sub_ne_zero.mp (Complex.slitPlane_ne_zero (hw i)))
  change deriv F w = _
  change (F w)⁻¹*deriv F w = _ at hD
  rw [← hD,← mul_assoc,mul_inv_cancel₀ hF,one_mul]

theorem deriv_gaussianInverseHeatIntegrand_dyson_conj {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (y : ℝ) (w : ℂ)
    (hw : ∀ i, w-(x i:ℂ) ∈ Complex.slitPlane)
    (hcw : ∀ i, conj w-(x i:ℂ) ∈ Complex.slitPlane) :
    deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y) (conj w) =
      conj (deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y) w) := by
  rw [deriv_gaussianInverseHeatIntegrand_eq_mul_phaseDeriv x ht y (conj w) hcw,
    deriv_gaussianInverseHeatIntegrand_eq_mul_phaseDeriv x ht y w hw,
    gaussianInverseHeatIntegrand_dyson_conj,dysonPhaseDeriv_conj,map_mul]

theorem dysonPairDescentGraph_path_neg (u v a : ℝ) :
    (dysonPairDescentGraph u v).path (-a) = conj ((dysonPairDescentGraph u v).path a) := by
  change (dysonPairDescentReal u v (-a):ℂ)+((-a:ℝ):ℂ)*I =
    conj ((dysonPairDescentReal u v a:ℂ)+(a:ℂ)*I)
  rw [dysonPairDescentReal_even]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

theorem dysonPairDescentGraph_velocity_neg_of_pos {u v a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) (1/8)) :
    (dysonPairDescentGraph u v).velocity (-a) = -conj ((dysonPairDescentGraph u v).velocity a) := by
  change (dysonPairDescentRealVelocity (-a):ℂ)+I = -conj ((dysonPairDescentRealVelocity a:ℂ)+I)
  have hna : -a < 0 := neg_neg_of_pos ha.1
  have hna' : ¬ -a < (-1/8:ℝ) := by linarith only [ha.2]
  have ha' : ¬ a < (-1/8:ℝ) := by linarith only [ha.1]
  simp only [dysonPairDescentRealVelocity,if_neg hna',if_pos hna,if_neg ha',
    if_neg (not_lt_of_ge ha.1.le),if_pos ha.2,map_add,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

end
end AggarwalHuang
