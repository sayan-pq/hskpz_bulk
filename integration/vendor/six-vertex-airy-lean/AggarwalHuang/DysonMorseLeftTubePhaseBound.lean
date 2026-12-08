import AggarwalHuang.DysonMorseLeftTubeSinglePoleBound
import AggarwalHuang.DysonDescentDerivativeSinglePolePhaseTransfer
import AggarwalHuang.ExponentialCutoffInverseMoment

/-! # Every normalized derivative-count descent sheet has a universal left-tube bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem dysonMorse_left_tube_derivative_phase_point_bound {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v P r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1000000 ≤ P) (hr : 0 < r)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹) (hSmall : 8*r ≤ v/400)
    {c z : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ)) :
    ∀ q : ℝ,0 < q →
      (r*‖dysonDescentDerivativeSinglePolePhaseIntegrand x t u v W z q‖ ≤ 48*Real.exp (-q)) ∧
      r*‖dysonDescentDerivativeSinglePolePhaseIntegrand x t u v W (star z) q‖ ≤ 48*Real.exp (-q) := by
  intro q hq
  have hPoint := dysonMorse_left_tube_descent_singlePole_bound x ht hv hMass hP hr hScale hSmall
    hc hDirection hz hLeft hNorm (hUpper ⟨q,hq⟩) hq.le (hPhase ⟨q,hq⟩)
  simpa only [dysonDescentDerivativeSinglePolePhaseIntegrand,
    positiveCurveExtension_of_pos W (stieltjesSpectralPoint u v) hq,neg_div,norm_neg] using hPoint

theorem integrable_positive_complex_of_scaled_exponential_bound {r C : ℝ} (hr : 0 < r)
    (F : ℝ → ℂ) (hMeas : Measurable F)
    (hBound : ∀ q : ℝ,0 < q → r*‖F q‖ ≤ C*Real.exp (-q)) :
    IntegrableOn F (Ioi (0:ℝ)) volume ∧
      (∫ q in Ioi (0:ℝ),‖F q‖) ≤ C/r ∧ ‖∫ q in Ioi (0:ℝ),F q‖ ≤ C/r := by
  have hMajor : IntegrableOn (fun q : ℝ => (C/r)*Real.exp (-q)) (Ioi (0:ℝ)) volume :=
    (integrableOn_exp_neg_Ioi (0:ℝ)).const_mul _
  have hDom : ∀ᵐ q ∂(volume.restrict (Ioi (0:ℝ))),‖F q‖ ≤ (C/r)*Real.exp (-q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
    have h : ‖F q‖ ≤ (C*Real.exp (-q))/r := (le_div_iff₀ hr).mpr
      (by simpa only [mul_comm] using hBound q hq)
    convert h using 1
    ring
  have hI : IntegrableOn F (Ioi (0:ℝ)) volume := hMajor.mono' hMeas.aestronglyMeasurable hDom
  have hIntegral := integral_mono_ae hI.norm hMajor hDom
  rw [integral_const_mul,integral_exp_neg_Ioi] at hIntegral
  simp only [neg_zero,Real.exp_zero,mul_one] at hIntegral
  exact ⟨hI,hIntegral,(norm_integral_le_integral_norm F).trans hIntegral⟩

theorem dysonMorse_left_tube_derivative_phase_integrable_norm_bound {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v P r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1000000 ≤ P) (hr : 0 < r)
    (hScale : ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹) (hSmall : 8*r ≤ v/400)
    {c z : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hLeft : (dysonSaddleMorseCoordinate x t u v z/c).re ≤ -r/8)
    (hNorm : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 2*r)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ)) :
    ∀ e : Bool,
      IntegrableOn (dysonDescentDerivativeSinglePolePhaseIntegrand x t u v W (if e then star z else z)) (Ioi (0:ℝ)) volume ∧
      (∫ q in Ioi (0:ℝ),‖dysonDescentDerivativeSinglePolePhaseIntegrand x t u v W (if e then star z else z) q‖) ≤ 48/r ∧
      ‖∫ q in Ioi (0:ℝ),dysonDescentDerivativeSinglePolePhaseIntegrand x t u v W (if e then star z else z) q‖ ≤ 48/r := by
  have hPoint := dysonMorse_left_tube_derivative_phase_point_bound x ht hv hMass hP hr hScale hSmall
    hc hDirection hz hLeft hNorm W hUpper hPhase
  intro e
  apply integrable_positive_complex_of_scaled_exponential_bound hr _
    (measurable_dysonDescentDerivativeSinglePolePhaseIntegrand x t u v W _)
  intro q hq
  cases e
  · exact (hPoint q hq).1
  · exact (hPoint q hq).2

end
end AggarwalHuang
