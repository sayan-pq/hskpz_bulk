import AggarwalHuang.DysonAscentGraphCrossingSign
import AggarwalHuang.C1UpperCurveEnclosing
import AggarwalHuang.PiecewiseAffineNullCrossing

/-!
# Almost-everywhere graph crossings on the actual capped ascent

The two vertical caps lie beyond the bounded real projection of the
actual descent graph. On the affine ascent core, collision occurs only
at its unique zero radial parameter. Reflection gives the lower half.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem dyson_capped_ascent_crossings_ae {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v Bγ : ℝ} (hv : 0 < v) (γ : VerticalGraph)
    (hBound : ∀ y,|(γ.path y).re| ≤ Bγ)
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (hReflect : ∀ y,γ.path (-y)=conj (γ.path y))
    (S : ℝ → ℂ) (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    {a b A B c d : ℝ} (ha : a < 0) (hb : 0 < b)
    (hcd : c < d)
    (hLeft : A < -Bγ-1) (hRight : Bγ+1 < B)
    (Γ : DysonEnclosingContour A B) (hLower : Γ.lower=Γ.upper.conjugate)
    (hLPath : ∀ q ∈ Icc A c,Γ.upper.path q=verticalLinePoint A
      (affineIntervalParameter 0 (S a).im A c q))
    (hMPath : ∀ q ∈ Icc c d,Γ.upper.path q=S (affineIntervalParameter a b c d q))
    (hRPath : ∀ q ∈ Icc d B,Γ.upper.path q=verticalLinePoint B
      (affineIntervalParameter (S b).im 0 d B q)) :
    (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc A B)),
      (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re) ∧
    (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc A B)),
      (γ.path (Γ.lower.path q).im).re ≠ (Γ.lower.path q).re) := by
  let f := fun q : ℝ => (γ.path (Γ.upper.path q).im).re-(Γ.upper.path q).re
  have hL (q : ℝ) (hq : q ∈ Icc A c) : f q ≠ 0 := by
    have hRe : (Γ.upper.path q).re=A := by rw [hLPath q hq,verticalLinePoint_re]
    have hB := (abs_le.mp (hBound (Γ.upper.path q).im)).1
    dsimp only [f]
    rw [hRe]
    linarith only [hB,hLeft]
  have hR (q : ℝ) (hq : q ∈ Icc d B) : f q ≠ 0 := by
    have hRe : (Γ.upper.path q).re=B := by rw [hRPath q hq,verticalLinePoint_re]
    have hB := (abs_le.mp (hBound (Γ.upper.path q).im)).2
    dsimp only [f]
    rw [hRe]
    linarith only [hB,hRight]
  have hM (q : ℝ) (hq : q ∈ Icc c d) : f q=0 ↔ affineIntervalParameter a b c d q=0 := by
    dsimp only [f]
    rw [sub_eq_zero,hMPath q hq]
    exact dyson_radial_ascent_graph_re_collision_iff_zero x hv γ hGraphSaddle hGraphPhase
      S hZero hUpper hPhase _
  have hUpperAE : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc A B)),f q ≠ 0 := by
    exact ae_ne_zero_of_negative_positive_affine_core f ha hb hcd hL hR hM
  have hCrossUpper : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc A B)),
      (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re :=
    hUpperAE.mono fun q hq => sub_ne_zero.mp hq
  refine ⟨hCrossUpper,hCrossUpper.mono ?_⟩
  intro q hq
  rw [hLower]
  change (γ.path (conj (Γ.upper.path q)).im).re ≠ (conj (Γ.upper.path q)).re
  rw [Complex.conj_im,Complex.conj_re,hReflect,Complex.conj_re]
  exact hq

theorem exists_dyson_enclosing_from_ascent_core_with_graph_crossings {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v Bγ : ℝ} (hv : 0 < v) (γ : VerticalGraph)
    (hBound : ∀ y,|(γ.path y).re| ≤ Bγ)
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (hReflect : ∀ y,γ.path (-y)=conj (γ.path y))
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hLeft : (S a).re < -Bγ-1) (hRight : Bγ+1 < (S b).re)
    (hCoreBound : ∀ r ∈ Icc a b,(S r).re ≤ (S b).re) :
    let A := (S a).re
    let B := (S b).re
    let pA := (S a).im
    let pB := (S b).im
    ∃ Γ : DysonEnclosingContour A B,Γ.lower=Γ.upper.conjugate ∧
      (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc A B)),
        (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re) ∧
      (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc A B)),
        (γ.path (Γ.lower.path q).im).re ≠ (Γ.lower.path q).re) ∧
      ∀ f : ℂ → ℂ,ContinuousOn f
        (verticalLinePoint A '' Icc 0 pA ∪ S '' Icc a b ∪ verticalLinePoint B '' Icc 0 pB) →
      Γ.upper.integral f=((VerticalGraph.vertical A).arc 0 pA).integral f+
        (c1DysonContourArc S hDiff hDeriv a b).integral f-
          ((VerticalGraph.vertical B).arc 0 pB).integral f := by
  intro A B pA pB
  have hNonneg : 0 ≤ Bγ := (abs_nonneg _).trans (hBound 0)
  have hAB : (S a).re < (S b).re := by linarith only [hLeft,hRight,hNonneg]
  obtain ⟨Γ,hLower,c,d,-,hcd,-,hLPath,hMPath,hRPath,hIntegral⟩ :=
    exists_dyson_enclosing_from_c1_upper_core_with_paths S hDiff hDeriv hUpper
      (ha.le.trans hb.le) hAB hCoreBound
  obtain ⟨hCrossU,hCrossL⟩ := dyson_capped_ascent_crossings_ae x hv γ hBound hGraphSaddle hGraphPhase
    hReflect S hZero hUpper hPhase ha hb hcd hLeft hRight Γ hLower hLPath hMPath hRPath
  exact ⟨Γ,hLower,hCrossU,hCrossL,hIntegral⟩

end
end AggarwalHuang
