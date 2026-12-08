import AggarwalHuang.DysonFarLeftCapCrossAlgebra
import AggarwalHuang.DysonCombinedCrossSourceReflection

/-! # Exact single-pole absolute masses under reflection of the true source -/
namespace AggarwalHuang
open Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem gaussianGraphSinglePoleAbsoluteMass_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (G : VerticalGraph) (t E : ℝ) (z : ℂ) :
    gaussianGraphSinglePoleAbsoluteMass G.negConj (dysonStartingPolynomial (fun i => -x i)) t (-E) (-conj z)=
      gaussianGraphSinglePoleAbsoluteMass G (dysonStartingPolynomial x) t E z := by
  unfold gaussianGraphSinglePoleAbsoluteMass
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [G.negConj_path,G.negConj_velocity,gaussianInverseHeatIntegrand_neg_conj_source]
    rw [show -conj (G.path y)- -conj z= -conj (G.path y-z) by simp only [map_sub];ring]
    simp only [norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_conj]

theorem norm_inverse_gaussian_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (z : ℂ) :
    ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial (fun i => -x i)) t (-E) (-conj z))⁻¹‖=
      ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹‖ := by
  rw [gaussianInverseHeatIntegrand_neg_conj_source]
  simp only [norm_inv,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_conj]

end
end AggarwalHuang
