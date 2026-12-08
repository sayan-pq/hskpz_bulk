import AggarwalHuang.DysonOrientedRadialAscent
import AggarwalHuang.C1UpperCurveEnclosing
import AggarwalHuang.UpperCurveCompactCore

/-!
# Actual enclosing contours built from the full Dyson ascent
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 1400000

theorem exists_dyson_capped_ascent_enclosing {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hSource : ∀ i,|x i| ≤ A) (R : ℝ) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ S : ℝ → ℂ,Differentiable ℝ S ∧ Continuous (deriv S) ∧ S 0=s ∧
      (∀ r,0 < (S r).im) ∧
      (∀ r,Φ (S r)=Φ s+((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) ∧
      ∃ a b : ℝ,a < 0 ∧ 0 < b ∧ (S a).re < -|R| ∧ |R| < (S b).re ∧
      ∃ γ : DysonContourArc a b,γ.path=S ∧ γ.velocity=deriv S ∧
      ∃ Γ : DysonEnclosingContour (S a).re (S b).re,
        (∀ i,x i ∈ Ioo (S a).re (S b).re) ∧ Γ.lower=Γ.upper.conjugate ∧
        ∀ f : ℂ → ℂ,ContinuousOn f
          (verticalLinePoint (S a).re '' Icc 0 (S a).im ∪ S '' Icc a b ∪
            verticalLinePoint (S b).re '' Icc 0 (S b).im) →
        Γ.upper.integral f=((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral f+
          γ.integral f-((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral f := by
  intro Φ s
  obtain ⟨S,hDiff,hDeriv,hZero,hUpper,hPhase,hRight,hLeft,hArc⟩ :=
    exists_dyson_global_oriented_radial_ascent x ht hv hMass k hHalf
  let T := max |R| A
  obtain ⟨a,b,ha,hb,hFarA,hFarB,hBound⟩ :=
    exists_upper_curve_core_bounded_right hDiff.continuous hRight hLeft T
  have hTA : A ≤ |T| := (le_max_right |R| A).trans (le_abs_self T)
  have hTR : |R| ≤ |T| := (le_max_left |R| A).trans (le_abs_self T)
  have hab : a ≤ b := ha.le.trans hb.le
  have hEnds : (S a).re < (S b).re := by linarith only [hFarA,hFarB,abs_nonneg T]
  obtain ⟨Γ,hLower,hIntegral⟩ := exists_dyson_enclosing_from_c1_upper_core S hDiff hDeriv hUpper hab hEnds hBound
  have hRange (i : Fin (m+1)) : x i ∈ Ioo (S a).re (S b).re := by
    have hX := abs_le.mp (hSource i)
    constructor <;> linarith only [hFarA,hFarB,hTA,hX.1,hX.2]
  refine ⟨S,hDiff,hDeriv,hZero,hUpper,hPhase,a,b,ha,hb,?_,?_,
    c1DysonContourArc S hDiff hDeriv a b,rfl,rfl,Γ,hRange,hLower,hIntegral⟩
  · linarith only [hFarA,hTR]
  · linarith only [hFarB,hTR]

end

end AggarwalHuang
