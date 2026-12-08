import AggarwalHuang.DysonGraphCountDividedDifference

/-! # Critical-point gauging of the exact graph count divided-difference integrand -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem dysonGraphCountDividedDifferenceIntegrand_eq_gauged {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (G : VerticalGraph) (u v s : ℂ) (y : ℝ)
    (hF : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E s ≠ 0) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    dysonGraphCountDividedDifferenceIntegrand x t E G u v y=
      G.velocity y*((F (G.path y)/F u)*(2*G.path y-u-v)/((G.path y-u)^2*(G.path y-v)^2)+
        (F (G.path y)/F s)*(F s*dslope (fun z => (F z)⁻¹) u v)/(G.path y-v)^2) := by
  intro F
  have hCancel : (F (G.path y)/F s)*F s=F (G.path y) := div_mul_cancel₀ _ hF
  have hTerm : (F (G.path y)/F s)*(F s*dslope (fun z => (F z)⁻¹) u v)=
      F (G.path y)*dslope (fun z => (F z)⁻¹) u v := by rw [←mul_assoc,hCancel]
  rw [hTerm]
  unfold dysonGraphCountDividedDifferenceIntegrand
  dsimp only [F]
  ring

theorem norm_dysonGraphCountDividedDifferenceIntegrand_le_gauged {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (G : VerticalGraph) (u v s : ℂ) (y : ℝ)
    (hF : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E s ≠ 0) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖dysonGraphCountDividedDifferenceIntegrand x t E G u v y‖ ≤
      ‖G.velocity y‖*(‖F (G.path y)/F u‖*(‖G.path y-u‖+‖G.path y-v‖)/
        (‖G.path y-u‖^2*‖G.path y-v‖^2)+
        ‖F (G.path y)/F s‖*‖F s*dslope (fun z => (F z)⁻¹) u v‖/‖G.path y-v‖^2) := by
  intro F
  rw [dysonGraphCountDividedDifferenceIntegrand_eq_gauged x t E G u v s y hF,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  simp only [norm_div,norm_mul,norm_pow]
  apply add_le_add _ (le_refl _)
  apply div_le_div_of_nonneg_right _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show 2*G.path y-u-v=(G.path y-u)+(G.path y-v) by ring]
  exact norm_add_le _ _

end
end AggarwalHuang
