import AggarwalHuang.DysonSteepGraphCountIdentity
import AggarwalHuang.DysonGlobalDescentVerticalGraph

/-!
# The general-source steep count formula has no curve-construction premise
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1300000

theorem exists_dyson_general_steep_count_formula {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : StrictMono x) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) :
    let E := dysonGraphEdge t x u v
    let Φ := finiteDysonPhase t E x
    let s := stieltjesSpectralPoint u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ∃ (γ : VerticalGraph) (L M : ℝ),0 < L ∧ 0 < M ∧ γ.path v=s ∧
      (∀ y,γ.path (-y)=conj (γ.path y)) ∧
      (∀ y,0 < y → (Φ (γ.path y)).im=(Φ s).im ∧ (Φ (γ.path y)).re ≤ (Φ s).re) ∧
      (∀ y,|(γ.path y).re| ≤ L) ∧ AEStronglyMeasurable γ.velocity volume ∧
      (∀ y,‖γ.velocity y‖ ≤ M) ∧
      ∃ (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)),S 0=s ∧
      (∀ r,0 < (S r).im) ∧ (∀ r,Φ (S r)=Φ s+((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) ∧
      Tendsto (fun r => (S r).re) atTop atTop ∧ Tendsto (fun r => (S r).re) atBot atBot ∧
      ∀ R : ℝ,∃ a b : ℝ,a < 0 ∧ 0 < b ∧ (S a).re < -|R| ∧ |R| < (S b).re ∧
      ∃ Γ : DysonEnclosingContour (S a).re (S b).re,
      (∀ i,x i ∈ Ioo (S a).re (S b).re) ∧ Γ.lower=Γ.upper.conjugate ∧
      (∀ f : ℂ → ℂ,ContinuousOn f
        (verticalLinePoint (S a).re '' Icc 0 (S a).im ∪ S '' Icc a b ∪
          verticalLinePoint (S b).re '' Icc 0 (S b).im) →
        Γ.upper.integral f=((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral f+
          (c1DysonContourArc S hDiff hDeriv a b).integral f-
            ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral f) ∧
      (deformedDysonCountMean t x E:ℂ)-(((k:ℝ)+1/2:ℝ):ℂ)=
        -((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral (fun z => (F z)⁻¹*
          ∫ y : ℝ,γ.velocity y*(deriv F (γ.path y)/(γ.path y-z))) := by
  intro E Φ s F
  obtain ⟨γ,L,M,hL,hM,hSaddle,hSource,hReflect,hImage,hBound,hVel,hVelocity⟩ :=
    exists_dyson_global_descent_verticalGraph x ht hv hMass k hHalf
  obtain ⟨S,hDiff,hDeriv,hZero,hUpper,hPhase,hRight,hLeft,hArcs⟩ :=
    exists_dyson_global_oriented_radial_ascent x ht hv hMass k hHalf
  refine ⟨γ,L,M,hL,hM,hSaddle,hReflect,hImage,hBound,hVel,hVelocity,
    S,hDiff,hDeriv,hZero,hUpper,hPhase,hRight,hLeft,?_⟩
  intro R
  exact exists_dyson_steepGraph_count_identity x hx ht hv hMass k hHalf γ hBound hVel hVelocity
    hReflect hSaddle (fun y hy => (hImage y hy).2) S hDiff hDeriv hZero hUpper hPhase hRight hLeft R

end

end AggarwalHuang
