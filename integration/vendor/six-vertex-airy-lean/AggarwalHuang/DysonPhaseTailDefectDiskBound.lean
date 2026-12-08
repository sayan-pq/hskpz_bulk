import AggarwalHuang.DysonPoleDefectDiskBound
import AggarwalHuang.DysonLocalPhaseBounds

/-! # An actual far-ascent tail has a uniformly bounded defect at a core point -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_large_ascent_phase_point_outside_saddle_disk {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v R q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR : 0 < R) (hScale : R ≤ v/400)
    {w : ℂ} (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ))
    (hq : 2*‖dysonSaddleHessian x u v‖*R^2 ≤ q) :
    R ≤ ‖w-stieltjesSpectralPoint u v‖ := by
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hKR : 0 < ‖dysonSaddleHessian x u v‖*R^2 := mul_pos hκ (sq_pos_of_pos hR)
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ 2*‖dysonSaddleHessian x u v‖*R^2).trans hq
  by_contra hN
  have hLocal := norm_finiteDysonPhase_sub_critical_le_local_square x ht hv hMass hScale (le_of_not_ge hN)
  rw [hPhase,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq0] at hLocal
  linarith only [hLocal,hq,hKR]

theorem dyson_ascent_tail_reflected_defect_le_forty {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v R a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR : 0 < R) (hScale : R ≤ v/400)
    (hab : a ≤ b) (U : DysonContourArc a b) (G : VerticalGraph)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (hSaddle : G.path v=stieltjesSpectralPoint u v)
    (hUpper : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hLeft : ∀ q ∈ Icc a b,(U.path q).re < (G.path (U.path q).im).re)
    (hPhase : ∀ q ∈ Icc a b,finiteDysonPhase t (dysonGraphEdge t x u v) x (U.path q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ))
    (ha : 2*‖dysonSaddleHessian x u v‖*R^2 ≤ a)
    {z : ℂ} (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ R/2) :
    ‖nativeReflectedSimplePoleLogDefect U z‖ ≤ 40 := by
  have hOutside (q : ℝ) (hq : q ∈ Icc a b) : R ≤ ‖U.path q-stieltjesSpectralPoint u v‖ :=
    dyson_large_ascent_phase_point_outside_saddle_disk x ht hv hMass hR hScale (hPhase q hq) (ha.trans hq.1)
  have hStar (q : ℝ) (hq : q ∈ Icc a b) : R ≤ ‖U.conjugate.path q-stieltjesSpectralPoint u v‖ := by
    have h := Complex.abs_im_le_norm (U.conjugate.path q-stieltjesSpectralPoint u v)
    simp only [Complex.sub_im,DysonContourArc.conjugate,Complex.conj_im,stieltjesSpectralPoint_im] at h
    have h'' := (neg_le_abs (-(U.path q).im-v)).trans h
    change R ≤ ‖conj (U.path q)-stieltjesSpectralPoint u v‖
    linarith only [h'',hUpper q hq,hScale,hv]
  have hZero : nativeReflectedSimplePoleLogDefect U (stieltjesSpectralPoint u v)=0 := by
    apply nativeReflectedSimplePoleLogDefect_eq_zero_of_graph_weak_right hab G U hReflection
    · simp only [stieltjesSpectralPoint_im,hSaddle,le_refl]
    · exact hLeft
  exact norm_nativeReflectedSimplePoleLogDefect_le_forty_of_outside_disk hab hR U hz hOutside hStar hZero

end
end AggarwalHuang
