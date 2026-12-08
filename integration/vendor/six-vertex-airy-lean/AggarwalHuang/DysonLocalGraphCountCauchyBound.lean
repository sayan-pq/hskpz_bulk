import AggarwalHuang.DysonLocalGaussianDerivativeDividedDifference
import AggarwalHuang.VerticalGraphLocalCauchyBound
import AggarwalHuang.VerticalGraphSimplePoleCrossing

/-! # Cauchy subtraction controls the finite local part of the actual count transform -/

namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem norm_dyson_local_graph_count_integral_le {n : ℕ}
    (x : Fin n → ℝ) {t u v R r L lo hi : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR0 : 0 ≤ R) (hR : R ≤ v/400)
    (hBudget : ‖dysonSaddleHessian x u v‖*R^2 ≤ 1/10)
    (G : VerticalGraph) (hOrder : lo ≤ hi) (hr : 0 < r)
    (hLength : (∫ y in lo..hi,‖G.velocity y‖) ≤ L)
    (hLocal : ∀ y ∈ Icc lo hi,‖G.path y-stieltjesSpectralPoint u v‖ ≤ R)
    {z : ℂ} (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ R)
    (hOff : (G.path z.im).re ≠ z.re)
    (hLoL : r ≤ ‖G.path lo-z‖) (hLoU : ‖G.path lo-z‖ ≤ 100*r)
    (hHiL : r ≤ ‖G.path hi-z‖) (hHiU : ‖G.path hi-z‖ ≤ 100*r) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ‖(∫ y in lo..hi,G.velocity y*(deriv F (G.path y)/(G.path y-z)))/F z‖ ≤
      8*‖dysonSaddleHessian x u v‖*L+768*‖dysonSaddleHessian x u v‖*R := by
  intro F
  let κ := ‖dysonSaddleHessian x u v‖
  let H := fun y => G.velocity y*(dslope (deriv F) z (G.path y)/F z)
  have hDF : Differentiable ℂ (deriv F) := by
    rw [←differentiableOn_univ]
    exact (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u v)).differentiableOn.deriv isOpen_univ
  have hHCont : Continuous (fun w : ℂ => dslope (deriv F) z w/F z) :=
    (differentiable_dslope_entire hDF z).continuous.div_const _
  have hHI : IntervalIntegrable H volume lo hi := by
    have h := DysonContourArc.intervalIntegrable_integrand hOrder (G.arc lo hi)
      (f := fun w : ℂ => dslope (deriv F) z w/F z) hHCont.continuousOn
    change IntervalIntegrable (fun y => G.velocity y*(dslope (deriv F) z (G.path y)/F z))
      volume lo hi at h
    exact h
  have hPoint (y : ℝ) (hy : y ∈ Icc lo hi) : ‖H y‖ ≤ (8*κ)*‖G.velocity y‖ := by
    have hBound := norm_dslope_deriv_gaussianInverseHeat_div_le_local_hessian x ht hv hMass hR0
      hR hBudget (hLocal y hy) hz
    change ‖dslope (deriv F) z (G.path y)/F z‖ ≤ 8*κ at hBound
    dsimp only [H]
    rw [norm_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hBound (norm_nonneg (G.velocity y))
  have hReg : ‖∫ y in lo..hi,H y‖ ≤ 8*κ*L := by
    calc
      _ ≤ ∫ y in lo..hi,‖H y‖ := intervalIntegral.norm_integral_le_integral_norm hOrder
      _ ≤ ∫ y in lo..hi,(8*κ)*‖G.velocity y‖ :=
        intervalIntegral.integral_mono_on hOrder hHI.norm
          ((G.intervalIntegrable_velocity lo hi).norm.const_mul (8*κ)) hPoint
      _ = (8*κ)*(∫ y in lo..hi,‖G.velocity y‖) := intervalIntegral.integral_const_mul _ _
      _ ≤ (8*κ)*L := mul_le_mul_of_nonneg_left hLength (by dsimp only [κ];positivity)
  have hPole := G.norm_integral_inv_le_128 z hOff hOrder hr hLoL hLoU hHiL hHiU
  have hGrad := norm_deriv_gaussianInverseHeat_div_le_local_linear x ht hv hMass hR0 hR hBudget hz hz
  change ‖deriv F z/F z‖ ≤ 6*κ*R at hGrad
  have hDecomp := G.integral_simplePole_decomposition hDF z hOff hOrder
  have hEq : (∫ y in lo..hi,G.velocity y*(deriv F (G.path y)/(G.path y-z)))/F z=
      (∫ y in lo..hi,H y)+(deriv F z/F z)*(∫ y in lo..hi,G.velocity y*(G.path y-z)⁻¹) := by
    rw [hDecomp,add_div]
    congr 1
    · rw [←intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only [H]
      ring
    · ring
  rw [hEq]
  have hMul := mul_le_mul hGrad hPole (norm_nonneg _) (by dsimp only [κ];positivity : 0 ≤ 6*κ*R)
  have hTri := norm_add_le (∫ y in lo..hi,H y)
    ((deriv F z/F z)*(∫ y in lo..hi,G.velocity y*(G.path y-z)⁻¹))
  rw [norm_mul] at hTri
  change ‖(∫ y in lo..hi,H y)+(deriv F z/F z)*(∫ y in lo..hi,G.velocity y*(G.path y-z)⁻¹)‖ ≤
    8*κ*L+768*κ*R
  nlinarith only [hTri,hReg,hMul]

end
end AggarwalHuang
