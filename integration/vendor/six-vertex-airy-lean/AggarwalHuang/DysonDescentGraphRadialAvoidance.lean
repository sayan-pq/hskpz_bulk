import AggarwalHuang.DysonDescentGraphPhaseDataAvoidance

/-! # Actual radial ascent crossings of the retained descent graphs have measure zero -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
namespace DysonDescentGraphPhaseData
variable {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
  {hMass : dysonHeightMass x u v=t⁻¹}

theorem ae_avoids_own_radial_ascent (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (μ : Measure ℝ) [NullSingletonClass μ] (e : Bool) :
    ∀ᵐ r ∂μ,(D.graph.path (dysonConjugateIf e (S r)).im).re ≠ (dysonConjugateIf e (S r)).re := by
  have hZero : μ ({0}:Set ℝ)=0 := measure_singleton 0
  have hNe := measure_eq_zero_iff_ae_notMem.mp hZero
  filter_upwards [hNe] with r hr
  have hr0 : r ≠ 0 := by simpa only [mem_singleton_iff] using hr
  rw [D.graph_re_conjugateIf,re_dysonConjugateIf]
  intro he
  have hEq : D.graph.path (S r).im=S r := Complex.ext he (D.graph.im_path _)
  have h := (D.phase (S r).im (hUpper r)).2
  rw [hEq,hPhase,Complex.add_re,Complex.ofReal_re] at h
  have hH : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hPositive : 0 < ‖dysonSaddleHessian x u v‖*r^2/2 := by positivity
  linarith only [h,hPositive]

theorem ae_avoids_other_radial_ascent (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    {b K : ℝ} (hab : dysonGraphEdge t x u v ≠ b) (hK : K ≠ 0)
    (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im) (c : ℂ)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=c+((K*r^2:ℝ):ℂ))
    (μ : Measure ℝ) [NullSingletonClass μ] (e : Bool) :
    ∀ᵐ r ∂μ,(D.graph.path (dysonConjugateIf e (S r)).im).re ≠ (dysonConjugateIf e (S r)).re := by
  have hFinite := finite_mixed_radial_ascent_graph_crossings x ht hab hK D.graph
    (fun y hy => (D.phase y hy).1) S hUpper c hPhase
  have hNull := hFinite.countable.measure_zero μ
  have hNe := measure_eq_zero_iff_ae_notMem.mp hNull
  filter_upwards [hNe] with r hr
  simpa only [D.graph_re_conjugateIf,re_dysonConjugateIf,mem_setOf_eq] using hr

end DysonDescentGraphPhaseData
end
end AggarwalHuang
