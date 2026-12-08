import AggarwalHuang.DysonGraphCountSplitBound

/-! # A local vertical count estimate, with its actual residue cut retained -/

namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonDescentGraphPhaseData.radius_mul_norm_vertical_count_le_of_local_interval
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v r lo hi c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (hr : 0 < r) (hSmall : 40*r ≤ v/400)
    (hBudget : ‖dysonSaddleHessian x u v‖*(40*r)^2 ≤ 1/10)
    (hOrder : lo ≤ hi)
    (hLength : (∫ y in lo..hi,‖D.graph.velocity y‖) ≤ 100*r)
    (hLocal : ∀ y ∈ Icc lo hi,‖D.graph.path y-stieltjesSpectralPoint u v‖ ≤ 40*r)
    {z : ℂ} (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ 40*r)
    (hOff : (D.graph.path z.im).re ≠ z.re) (hc : z.re < c)
    (hLoL : r ≤ ‖D.graph.path lo-z‖) (hLoU : ‖D.graph.path lo-z‖ ≤ 100*r)
    (hHiL : r ≤ ‖D.graph.path hi-z‖) (hHiU : ‖D.graph.path hi-z‖ ≤ 100*r)
    (hGap : ∀ y ∉ Icc lo hi,4*r ≤ ‖D.graph.path y-z‖) :
    r*‖dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z‖ ≤ 40000 := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let κ := ‖dysonSaddleHessian x u v‖
  have hGraph := D.norm_graph_count_integrand_le_of_local_interval
    (by positivity : 0 ≤ 40*r) hSmall hBudget hOrder hr hLength hLocal hz hOff hLoL hLoU hHiL hHiU hGap
  have hGrad := norm_deriv_gaussianInverseHeat_div_le_local_linear x ht hv hMass
    (by positivity : 0 ≤ 40*r) hSmall hBudget hz hz
  change ‖deriv F z/F z‖ ≤ 6*κ*(40*r) at hGrad
  have hCut : ‖dysonGraphCutLogDerivative x t (dysonGraphEdge t x u v) D.graph z‖ ≤ 240*κ*r := by
    dsimp only [dysonGraphCutLogDerivative]
    split_ifs
    · rw [←div_eq_inv_mul]
      linarith only [hGrad]
    · simp only [norm_zero]
      dsimp only [κ]
      positivity
  have hExt := dysonGraphCountIntegrand_eq_extension_of_separated x ht
    (dysonGraphEdge t x u v) c D.graph D.bounded_re D.velocity_measurable D.velocity_bound hOff hc
  unfold dysonGraphCountExtension at hExt
  have hEq : I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z=
      dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z+
        (2*Real.pi*I:ℂ)*dysonGraphCutLogDerivative x t (dysonGraphEdge t x u v) D.graph z := by
    linear_combination -hExt
  have hTri := norm_add_le
    (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z)
    ((2*Real.pi*I:ℂ)*dysonGraphCutLogDerivative x t (dysonGraphEdge t x u v) D.graph z)
  rw [←hEq,norm_mul,norm_I,one_mul,norm_mul] at hTri
  have hCoeff : ‖(2*Real.pi*I:ℂ)‖ ≤ 8 := by
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,norm_I,mul_one]
    linarith only [Real.pi_lt_four]
  have hCutBound := mul_le_mul hCoeff hCut (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 8)
  have hK : 0 ≤ κ := norm_nonneg _
  have hScale : κ*r^2 ≤ 1 := by
    change κ*(40*r)^2 ≤ 1/10 at hBudget
    nlinarith only [hBudget,hK,sq_nonneg r]
  have hQ : ‖dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z‖ ≤ 33440*κ*r+3/r := by
    change ‖dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) D.graph z‖ ≤
      8*κ*(100*r)+768*κ*(40*r)+3/r at hGraph
    nlinarith only [hTri,hGraph,hCutBound]
  have hMul := mul_le_mul_of_nonneg_left hQ hr.le
  have hCancel : r*(3/r)=3 := by field_simp
  nlinarith only [hMul,hCancel,hScale]

end
end AggarwalHuang
