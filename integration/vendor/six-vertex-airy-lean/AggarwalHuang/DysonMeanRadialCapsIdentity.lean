import AggarwalHuang.DysonCappedGraphCountRemainder
import AggarwalHuang.DysonSteepGraphCountIdentity

/-!
# The finite real count error as actual radial core and vertical caps
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1400000

theorem exists_dyson_countMean_eq_radial_caps {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : StrictMono x) {t u v L M : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (γ : VerticalGraph)
    (hBound : ∀ y,|(γ.path y).re| ≤ L) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M) (hReflect : ∀ y,γ.path (-y)=conj (γ.path y))
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) (R : ℝ) :
    let E := dysonGraphEdge t x u v
    let H := dysonGraphCountIntegrand x t E γ
    ∃ a b : ℝ,a < 0 ∧ 0 < b ∧ (S a).re < -|R| ∧ |R| < (S b).re ∧
      deformedDysonCountMean t x E-((k:ℝ)+1/2)=
        (4*Real.pi^2)⁻¹*(2*(
          ((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral H+
          (c1DysonContourArc S hDiff hDeriv a b).integral H-
          ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral H).re) := by
  intro E H
  let R' := |R|+|L|+1
  have hLargeR : |R| < |R'| := by
    have h := le_abs_self R'
    have hL := abs_nonneg L
    dsimp only [R'] at h
    linarith only [h,hL]
  have hLargeL : L < |R'| := by
    have h := le_abs_self R'
    have hL := le_abs_self L
    have hR := abs_nonneg R
    dsimp only [R'] at h
    linarith only [h,hL,hR]
  obtain ⟨a,b,ha,hb,hFarA,hFarB,Γ,hSource,hLower,hCrossL,hCrossU,hIntegral,hIdentity⟩ :=
    exists_dyson_steepGraph_count_identity_with_crossings x hx ht hv hMass k hHalf γ hBound hVel hVelocity
      hReflect hGraphSaddle hGraphPhase S hDiff hDeriv hZero hUpper hPhase hRight hLeft R'
  have hEven (y : ℝ) : (γ.path (-y)).re=(γ.path y).re := by rw [hReflect,Complex.conj_re]
  have hRem := dyson_capped_graph_count_remainder_eq_real_caps_core x ht hv hMass γ hBound hVel hVelocity
    hEven hGraphSaddle hGraphPhase S hDiff hDeriv hZero hUpper hPhase ha.le hb.le
      (by linarith only [hFarA,hLargeL]) (hLargeL.trans hFarB) hSource Γ hLower hCrossL hCrossU hIntegral
  let J := ((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral H+
    (c1DysonContourArc S hDiff hDeriv a b).integral H-
    ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral H
  change Γ.integral H= -((2*J.re:ℝ):ℂ) at hRem
  change (deformedDysonCountMean t x E:ℂ)-(((k:ℝ)+1/2:ℝ):ℂ)=
    -((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral H at hIdentity
  rw [hRem] at hIdentity
  simp only [neg_mul,mul_neg,neg_neg] at hIdentity
  have hReal : deformedDysonCountMean t x E-((k:ℝ)+1/2)=(4*Real.pi^2)⁻¹*(2*J.re) := by
    exact_mod_cast hIdentity
  exact ⟨a,b,ha,hb,by linarith only [hFarA,hLargeR],by linarith only [hFarB,hLargeR],hReal⟩

end

end AggarwalHuang
