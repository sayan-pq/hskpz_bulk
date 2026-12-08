import AggarwalHuang.DysonCountConjugation

/-! # Exact Gaussian source reflection, including its polynomial sign -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem gaussianInverseHeatIntegrand_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (z : ℂ) :
    gaussianInverseHeatIntegrand (dysonStartingPolynomial (fun i => -x i)) t (-E) (-conj z)=
      (-1:ℂ)^n*conj (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z) := by
  have hTerm (i : Fin n) : -conj z-((-x i:ℝ):ℂ)= -conj (z-(x i:ℂ)) := by
    simp only [Complex.ofReal_neg,map_sub,Complex.conj_ofReal]
    ring
  have hPoly : (dysonStartingPolynomial (fun i => -x i)).eval (-conj z)=
      (-1:ℂ)^n*conj ((dysonStartingPolynomial x).eval z) := by
    simp only [dysonStartingPolynomial,Lagrange.eval_nodal]
    simp_rw [hTerm]
    rw [Finset.prod_neg]
    simp only [Finset.card_univ,Fintype.card_fin,map_prod]
  have hQuadratic : (-conj z-((-E:ℝ):ℂ))^2/((2*t:ℝ):ℂ)=
      conj ((z-(E:ℂ))^2/((2*t:ℝ):ℂ)) := by
    simp only [map_div₀,map_pow,map_sub,Complex.conj_ofReal,Complex.ofReal_neg]
    ring
  unfold gaussianInverseHeatIntegrand
  rw [hPoly,hQuadratic,Complex.exp_conj,map_mul]
  ring

theorem gaussian_ratio_neg_conj_source {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (w z : ℂ) :
    gaussianInverseHeatIntegrand (dysonStartingPolynomial (fun i => -x i)) t (-E) (-conj w)/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial (fun i => -x i)) t (-E) (-conj z)=
        conj (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z) := by
  rw [gaussianInverseHeatIntegrand_neg_conj_source,gaussianInverseHeatIntegrand_neg_conj_source,
    mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (-1:ℂ)≠0)),map_div₀]

end
end AggarwalHuang
