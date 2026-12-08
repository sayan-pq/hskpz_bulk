import AggarwalHuang.DysonGraphCountHalfPhase
import AggarwalHuang.DysonCappedAscentCutResidue
import AggarwalHuang.DysonCappedAscentCrossings
import AggarwalHuang.UpperCurveCompactCore

/-!
# The actual count error on arbitrarily large capped steep contours
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1600000

theorem exists_dyson_steepGraph_count_identity_with_crossings {m : ℕ} (x : Fin (m+1) → ℝ)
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
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ∃ a b : ℝ,a < 0 ∧ 0 < b ∧ (S a).re < -|R| ∧ |R| < (S b).re ∧
      ∃ Γ : DysonEnclosingContour (S a).re (S b).re,
      (∀ i,x i ∈ Ioo (S a).re (S b).re) ∧ Γ.lower=Γ.upper.conjugate ∧
      (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (S a).re (S b).re)),
        (γ.path (Γ.lower.path q).im).re ≠ (Γ.lower.path q).re) ∧
      (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (S a).re (S b).re)),
        (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re) ∧
      (∀ f : ℂ → ℂ,ContinuousOn f
        (verticalLinePoint (S a).re '' Icc 0 (S a).im ∪ S '' Icc a b ∪
          verticalLinePoint (S b).re '' Icc 0 (S b).im) →
        Γ.upper.integral f=((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral f+
          (c1DysonContourArc S hDiff hDeriv a b).integral f-
            ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral f) ∧
      (deformedDysonCountMean t x E:ℂ)-(((k:ℝ)+1/2:ℝ):ℂ)=
        -((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral (fun z => (F z)⁻¹*
          ∫ y : ℝ,γ.velocity y*(deriv F (γ.path y)/(γ.path y-z))) := by
  intro E F
  let A := ∑ i,|x i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hX (i : Fin (m+1)) : |x i| ≤ A :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  let T := |L|+A+|R|+2
  have hT : T ≤ |T| := le_abs_self T
  have hLarge : L+1 < |T| := by
    have hL := le_abs_self L
    have hR := abs_nonneg R
    dsimp only [T] at hT
    linarith only [hT,hL,hR,hA]
  have hLargeA : A < |T| := by
    have hL := abs_nonneg L
    have hR := abs_nonneg R
    dsimp only [T] at hT
    linarith only [hT,hL,hR]
  have hLargeR : |R| < |T| := by
    have hL := abs_nonneg L
    dsimp only [T] at hT
    linarith only [hT,hL,hA]
  obtain ⟨a,b,ha,hb,hFarA,hFarB,hCoreBound⟩ :=
    exists_upper_curve_core_bounded_right hDiff.continuous hRight hLeft T
  have hLeftCap : (S a).re < -L-1 := by linarith only [hFarA,hLarge]
  have hRightCap : L+1 < (S b).re := hLarge.trans hFarB
  have hInside (i : Fin (m+1)) : x i ∈ Ioo (S a).re (S b).re := by
    have hXi := abs_le.mp (hX i)
    constructor <;> linarith only [hXi.1,hXi.2,hFarA,hFarB,hLargeA]
  have hAB : (S a).re < (S b).re := by linarith only [hFarA,hFarB,abs_nonneg T]
  obtain ⟨Γ,hLower,hCrossU,hCrossL,hIntegral⟩ :=
    exists_dyson_enclosing_from_ascent_core_with_graph_crossings x hv γ hBound hGraphSaddle hGraphPhase
      hReflect S hDiff hDeriv hZero hUpper hPhase ha hb hLeftCap hRightCap hCoreBound
  have hEven (y : ℝ) : (γ.path (-y)).re=(γ.path y).re := by rw [hReflect,Complex.conj_re]
  have hCut := dyson_capped_ascent_graph_cut_residue x ht hv hMass γ hBound hEven hGraphSaddle
    hGraphPhase S hDiff hDeriv hZero hUpper hPhase hRight hLeft ha.le hb.le
      (by linarith only [hLeftCap]) (by linarith only [hRightCap]) hInside Γ hLower hIntegral
  have hIdentity := deformedDysonCountMean_sub_halfPhase_eq_graphContour_of_cut_residue
    x hx ht k hHalf hAB Γ hInside γ hBound hVel hVelocity hCrossL hCrossU hCut
  exact ⟨a,b,ha,hb,by linarith only [hFarA,hLargeR],by linarith only [hFarB,hLargeR],
    Γ,hInside,hLower,hCrossL,hCrossU,hIntegral,hIdentity⟩

theorem exists_dyson_steepGraph_count_identity {m : ℕ} (x : Fin (m+1) → ℝ)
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
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ∃ a b : ℝ,a < 0 ∧ 0 < b ∧ (S a).re < -|R| ∧ |R| < (S b).re ∧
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
  intro E F
  obtain ⟨a,b,ha,hb,hFarA,hFarB,Γ,hInside,hLower,hCrossL,hCrossU,hIntegral,hIdentity⟩ :=
    exists_dyson_steepGraph_count_identity_with_crossings x hx ht hv hMass k hHalf γ hBound hVel hVelocity
      hReflect hGraphSaddle hGraphPhase S hDiff hDeriv hZero hUpper hPhase hRight hLeft R
  exact ⟨a,b,ha,hb,hFarA,hFarB,Γ,hInside,hLower,hIntegral,hIdentity⟩

end

end AggarwalHuang
