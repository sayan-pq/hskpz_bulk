import AggarwalHuang.DysonCappedFarRectangleBounds
import AggarwalHuang.DysonVerticalCapLogNorm
import AggarwalHuang.DysonTwoSaddleGaussianFactor

/-! # Actual far vertical caps retain the ascent real-phase cutoff -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem re_finiteDysonPhase_vertical_cap_far_ge {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|)
    {b h : ℝ} (hb : 0 ≤ b) (hbh : b ≤ h) (hh : 0 < h) :
    (finiteDysonPhase t E x (verticalLinePoint U h)).re ≤
      (finiteDysonPhase t E x (verticalLinePoint U b)).re := by
  have hNode (r : ℝ) (i : Fin n) : verticalLinePoint U r ≠ (x i:ℂ) := by
    intro he
    have hEq := congrArg Complex.re he
    have hU : U=x i := by simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,
      Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] using hEq
    rw [hU] at hFar
    linarith only [hFar,hSource i,Real.sqrt_nonneg ((n:ℝ)*t)]
  have hInv := norm_inv_gaussian_dyson_vertical_cap_far_le x ht E U A hSource hFar hb hbh hh
  dsimp only at hInv
  have hNorm : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (verticalLinePoint U b)‖=
      Real.exp (finiteDysonPhase t E x (verticalLinePoint U b)).re := by
    rw [←exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t E _ (hNode b),Complex.norm_exp]
  rw [norm_inv,hNorm,←Real.exp_neg] at hInv
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp hInv)

theorem DysonRealCappedFarArcPair.left_real_phase_cutoff {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P T A : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hP : 0 < P) (hSource : ∀ i,|x i| ≤ A)
    (S : ℝ → ℂ) (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    {GA GB : VerticalGraph}
    (C : DysonRealCappedFarArcPair S GA GB (dysonResidueRadialCutoff x u v P) T)
    (hFar : A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1 ≤ |(S (-T)).re|) :
    ∀ q ∈ Icc (-T-1) (-dysonResidueRadialCutoff x u v P),
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re+(P^2)⁻¹ ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (C.leftArc.path q)).re := by
  let r := dysonResidueRadialCutoff x u v P
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hEnd (p : ℝ) (hp : r^2 ≤ p^2) :
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re+(P^2)⁻¹ ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)).re := by
    rw [hPhase]
    simp only [Complex.add_re,Complex.ofReal_re]
    rw [←hScale]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (by norm_num)) _
  intro q hq
  by_cases hqT : q ≤ -T
  · have hCap := C.left_cap q ⟨hq.1,hqT⟩
    rw [hCap]
    have hRange := affineIntervalParameter_mapsTo (hUpper (-T)).le
      (show -T-1 < -T by linarith) ⟨hq.1,hqT⟩
    have hV := re_finiteDysonPhase_vertical_cap_far_ge x ht (dysonGraphEdge t x u v)
      (S (-T)).re A hSource hFar hRange.1 hRange.2 (hUpper (-T))
    rw [show verticalLinePoint (S (-T)).re (S (-T)).im=S (-T) from Complex.re_add_im _] at hV
    apply (hEnd (-T) ?_).trans hV
    simpa only [neg_sq] using (sq_le_sq₀ hr.le (hr.le.trans C.order)).mpr C.order
  · rw [C.left_radial q ⟨le_of_not_ge hqT,hq.2⟩]
    apply hEnd q
    have hqR : r ≤ -q := by linarith only [hq.2]
    have hq0 : 0 ≤ -q := hr.le.trans hqR
    simpa only [neg_sq] using (sq_le_sq₀ hr.le hq0).mpr hqR

end
end AggarwalHuang
