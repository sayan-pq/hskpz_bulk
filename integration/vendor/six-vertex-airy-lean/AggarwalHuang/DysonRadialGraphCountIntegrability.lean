import AggarwalHuang.DysonGraphCountContourExtension

/-!
# Actual iterated radial count integrability including the shared saddle
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 1200000

theorem intervalIntegrable_radial_graph_count_outer {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v B M a b : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (γ : VerticalGraph) (hBound : ∀ y,|(γ.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable γ.velocity volume) (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M)
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (hab : a ≤ b) :
    IntervalIntegrable (fun r : ℝ => deriv S r*
      dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) γ (S r)) volume a b := by
  let E := dysonGraphEdge t x u v
  let K := S '' Icc a b
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Complex.continuous_re.comp hDiff.continuous).continuousOn :
      ContinuousOn (fun r : ℝ => (S r).re) (Icc a b))
  let c := C+1
  have hRe (z : ℂ) (hz : z ∈ K) : z.re < c := by
    rcases hz with ⟨r,hr,rfl⟩
    have hAbs : |(S r).re| ≤ C := by simpa only [Function.comp_def, Real.norm_eq_abs] using hC r hr
    exact ((le_abs_self _).trans hAbs).trans_lt (by dsimp only [c];linarith)
  have hF (z : ℂ) (hz : z ∈ K) : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z ≠ 0 := by
    rcases hz with ⟨r,hr,rfl⟩
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    have h := congrArg Complex.im he
    exact (hUpper r).ne' (by simpa only [Complex.ofReal_im] using h)
  have hCut : ContinuousOn (dysonGraphCutLogDerivative x t E γ) K := by
    rintro z ⟨r,hr,rfl⟩
    exact (continuousAt_dysonGraphCutLogDerivative_radial_ascent x ht hv hMass γ hGraphSaddle
      hGraphPhase S hZero hUpper hPhase r).continuousWithinAt
  have hExtension := continuousOn_dysonGraphCountExtension x ht E c γ K hRe hF hCut
  have hI := (c1DysonContourArc S hDiff hDeriv a b).intervalIntegrable_integrand hab hExtension
  have hNo : ∀ᵐ r : ℝ ∂volume,r ≠ 0 := ae_iff.mpr (by simp)
  apply hI.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc,ae_restrict_of_ae hNo] with r hr hrNe
  rw [uIoc_of_le hab] at hr
  have hSep : (γ.path (S r).im).re ≠ (S r).re := by
    intro he
    exact hrNe ((dyson_radial_ascent_graph_re_collision_iff_zero x hv γ hGraphSaddle
      hGraphPhase S hZero hUpper hPhase r).mp he)
  change deriv S r*dysonGraphCountExtension x t E c γ (S r)=
    deriv S r*dysonGraphCountIntegrand x t E γ (S r)
  rw [dysonGraphCountIntegrand_eq_extension_of_separated x ht E c γ hBound hVel hVelocity hSep
    (hRe _ ⟨r,⟨hr.1.le,hr.2⟩,rfl⟩)]

end

end AggarwalHuang
