import AggarwalHuang.DysonLocalGaussianDividedDifference

/-! # The derivative of the actual Gaussian has a uniform local divided difference -/

namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section

theorem exists_hasDerivAt_deriv_gaussianInverseHeat_local_bound {n : ℕ}
    (x : Fin n → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR0 : 0 ≤ R) (hR : R ≤ v/400)
    (hBudget : ‖dysonSaddleHessian x u v‖*R^2 ≤ 1/10)
    {w z : ℂ} (hw : ‖w-stieltjesSpectralPoint u v‖ ≤ R)
    (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ R) :
    ∃ B : ℂ, HasDerivAt
      (deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v))) B w ∧
      ‖B/gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) z‖ ≤
        8*‖dysonSaddleHessian x u v‖ := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let D := fun q : ℂ => (q-(dysonGraphEdge t x u v:ℂ))/(t:ℂ)+∑ i,(q-(x i:ℂ))⁻¹
  let κ := ‖dysonSaddleHessian x u v‖
  have hUpper := im_pos_of_norm_sub_saddle_le_height_fraction hv hR hw
  have hLocal : ‖w-stieltjesSpectralPoint u v‖ ≤ v/2 := by linarith only [hw,hR,hv]
  obtain ⟨A,hA,hError⟩ := hasDerivAt_dysonPhaseDeriv_near_saddle x ht hv hMass hLocal
  change HasDerivAt D A w at hA
  have hAnorm : ‖A‖ ≤ 2*κ := by
    have hTri := norm_sub_le_norm_sub_add_norm_sub A (dysonSaddleHessian x u v) 0
    simp only [sub_zero] at hTri
    have hFactor : 9/v*R ≤ 1 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hv).mpr (by linarith only [hR,hv])
    have hSmall := mul_le_mul_of_nonneg_left hFactor (norm_nonneg (dysonSaddleHessian x u v))
    change κ*(9/v*R) ≤ κ*1 at hSmall
    have hErr : ‖A-dysonSaddleHessian x u v‖ ≤ κ := by
      refine hError.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 9*κ/v)
      change 9*κ/v*‖w-stieltjesSpectralPoint u v‖ ≤ κ
      calc
        _ ≤ 9*κ/v*R := h1
        _ = κ*(9/v*R) := by ring
        _ ≤ κ := by simpa only [mul_one] using hSmall
    change ‖A‖ ≤ 2*‖dysonSaddleHessian x u v‖
    linarith only [hTri,hErr]
  have hEq (q : ℂ) (hq : 0 < q.im) : deriv F q=F q*D q := by
    exact deriv_gaussianInverseHeatIntegrand_eq_mul_phaseDeriv x ht _ q (fun i =>
      Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hq.ne')))
  have hFD := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
    (dysonGraphEdge t x u v) w).hasDerivAt
  have hB : HasDerivAt (deriv F) (deriv F w*D w+F w*A) w := by
    apply (hFD.mul hA).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hUpper)] with q hq
    exact hEq q hq
  let B := F w*((D w)^2+A)
  have hB' : HasDerivAt (deriv F) B w := by
    convert hB using 1
    rw [hEq w hUpper]
    dsimp only [B]
    ring
  refine ⟨B,hB',?_⟩
  have hDnorm : ‖D w‖ ≤ 2*κ*R := by
    have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hUpper.ne'))
    change ‖(w-(dysonGraphEdge t x u v:ℂ))/(t:ℂ)+∑ i,(w-(x i:ℂ))⁻¹‖ ≤ 2*κ*R
    rw [←(hasDerivAt_finiteDysonPhase x ht (dysonGraphEdge t x u v) w hSlit).deriv]
    exact norm_deriv_finiteDysonPhase_le_local_linear x ht hv hMass hR0 hR hw
  have hRatio := dyson_local_gaussian_ratio_norm_le_three x ht hv hMass hR hBudget hw hz
  change ‖F w/F z‖ ≤ 3 at hRatio
  have hDsquare : ‖D w‖^2 ≤ (2*κ*R)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hDnorm 2
  have hSum : ‖(D w)^2+A‖ ≤ 4*κ^2*R^2+2*κ := by
    have h := norm_add_le ((D w)^2) A
    rw [norm_pow] at h
    nlinarith only [h,hDsquare,hAnorm]
  have hK : 0 ≤ κ := norm_nonneg _
  have hBudget' : κ*R^2 ≤ 1/10 := hBudget
  have hSmall := mul_le_mul_of_nonneg_left hBudget' hK
  change ‖B/F z‖ ≤ 8*κ
  rw [show B/F z=(F w/F z)*((D w)^2+A) by dsimp only [B];ring,norm_mul]
  have hMul := mul_le_mul hRatio hSum (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
  nlinarith only [hMul,hSmall]

theorem norm_dslope_deriv_gaussianInverseHeat_div_le_local_hessian {n : ℕ}
    (x : Fin n → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR0 : 0 ≤ R) (hR : R ≤ v/400)
    (hBudget : ‖dysonSaddleHessian x u v‖*R^2 ≤ 1/10)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁-stieltjesSpectralPoint u v‖ ≤ R)
    (hz₂ : ‖z₂-stieltjesSpectralPoint u v‖ ≤ R) :
    ‖dslope (deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u v))) z₂ z₁/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) z₂‖ ≤
        8*‖dysonSaddleHessian x u v‖ := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let L := 8*‖dysonSaddleHessian x u v‖
  have hUpper₂ := im_pos_of_norm_sub_saddle_le_height_fraction hv hR hz₂
  have hF₂ : F z₂ ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t
    (dysonGraphEdge t x u v) z₂ (fun i h => hUpper₂.ne' (by rw [h];simp))
  have hFPos : 0 < ‖F z₂‖ := norm_pos_iff.mpr hF₂
  have hWitness (w : ℂ) (hw : w ∈ Metric.closedBall (stieltjesSpectralPoint u v) R) :
      ∃ B : ℂ, HasDerivAt (deriv F) B w ∧ ‖B‖ ≤ L*‖F z₂‖ := by
    obtain ⟨B,hB,hBound⟩ := exists_hasDerivAt_deriv_gaussianInverseHeat_local_bound x ht hv hMass
      hR0 hR hBudget
      (show ‖w-stieltjesSpectralPoint u v‖ ≤ R by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw) hz₂
    refine ⟨B,hB,?_⟩
    change ‖B/F z₂‖ ≤ L at hBound
    rw [norm_div] at hBound
    exact (div_le_iff₀ hFPos).mp hBound
  have hMem₂ : z₂ ∈ Metric.closedBall (stieltjesSpectralPoint u v) R := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz₂
  by_cases hEq : z₁=z₂
  · subst z₁
    obtain ⟨B,hB,hBound⟩ := hWitness z₂ hMem₂
    change ‖dslope (deriv F) z₂ z₂/F z₂‖ ≤ L
    rw [dslope_same,hB.deriv,norm_div]
    exact (div_le_iff₀ hFPos).mpr hBound
  have hHas (w : ℂ) (hw : w ∈ Metric.closedBall (stieltjesSpectralPoint u v) R) :
      HasDerivWithinAt (deriv F) (deriv (deriv F) w)
        (Metric.closedBall (stieltjesSpectralPoint u v) R) w :=
    (hWitness w hw).choose_spec.1.differentiableAt.hasDerivAt.hasDerivWithinAt
  have hBound (w : ℂ) (hw : w ∈ Metric.closedBall (stieltjesSpectralPoint u v) R) :
      ‖deriv (deriv F) w‖ ≤ L*‖F z₂‖ := by
    obtain ⟨B,hB,hBound⟩ := hWitness w hw
    rw [hB.deriv]
    exact hBound
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hHas hBound
    (convex_closedBall (stieltjesSpectralPoint u v) R) hMem₂
    (show z₁ ∈ Metric.closedBall (stieltjesSpectralPoint u v) R by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hz₁)
  change ‖dslope (deriv F) z₂ z₁/F z₂‖ ≤ L
  rw [dslope_of_ne _ hEq,slope_def_field,norm_div,norm_div]
  apply (div_le_iff₀ hFPos).mpr
  apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hEq))).mpr
  exact hMV

end
end AggarwalHuang
