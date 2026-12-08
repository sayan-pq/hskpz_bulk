import AggarwalHuang.DysonReflectedCauchyReciprocity
import AggarwalHuang.GaussianGraphCauchyMeasurable
import AggarwalHuang.DysonGraphCountIntegrandContinuity

/-! # Finite four-sector reciprocity for the actual Gaussian graph-count transform -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem measurable_dysonGraphCountIntegrand {n : ℕ} (x : Fin n → ℝ)
    (t E : ℝ) (G : VerticalGraph) : Measurable (dysonGraphCountIntegrand x t E G) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let K : ℂ × ℝ → ℂ := fun p => G.velocity p.2*(deriv F (G.path p.2)/(G.path p.2-p.1))
  have hP : Measurable (fun p : ℂ × ℝ => G.path p.2) := G.continuous_path.measurable.comp measurable_snd
  have hFD : Measurable (deriv F) := (continuous_gaussianInverseHeatIntegrand_deriv _ t E).measurable
  have hK : Measurable K := (G.measurable_velocity.comp measurable_snd).mul
    ((hFD.comp hP).div (hP.sub measurable_fst))
  have hI : Measurable (fun z : ℂ => ∫ y,K (z,y)) := hK.stronglyMeasurable.integral_prod_right'.measurable
  exact (differentiable_gaussianInverseHeatIntegrand _ t E).continuous.measurable.inv.mul hI

theorem dyson_graph_count_reflected_cauchy_reciprocity_finite {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hUpperU : ∀ q ∈ Icc a b,0 < (U.path q).im)
    (hUpperV : ∀ r ∈ Icc c d,0 < (V.path r).im)
    (hGraphU : ∀ q ∈ Icc a b,(G.path (U.path q).im).re ≠ (U.path q).re)
    (hGraphV : ∀ r ∈ Icc c d,(G.path (V.path r).im).re ≠ (V.path r).re)
    (hNo : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,U.path q ≠ V.path r) :
    let H := dysonGraphCountIntegrand x t E G
    nativeCauchyReciprocityPair U V H-
      nativeCauchyReciprocityPair U V.conjugate H-
      nativeCauchyReciprocityPair U.conjugate V H+
      nativeCauchyReciprocityPair U.conjugate V.conjugate H=
      -(nativeDividedDifferencePair U V H-
        nativeDividedDifferencePair U V.conjugate H-
        nativeDividedDifferencePair U.conjugate V H+
        nativeDividedDifferencePair U.conjugate V.conjugate H) := by
  intro H
  have hCont {l u : ℝ} (A : DysonContourArc l u)
      (hAUpper : ∀ q ∈ Icc l u,0 < (A.path q).im)
      (hAGraph : ∀ q ∈ Icc l u,(G.path (A.path q).im).re ≠ (A.path q).re) :
      ContinuousOn H (A.path '' Icc l u) ∧ ContinuousOn H (A.conjugate.path '' Icc l u) := by
    constructor
    · rintro z ⟨q,hq,rfl⟩
      exact (continuousAt_dysonGraphCountIntegrand_upper_of_separated x ht E G hB hVel hM
        (hAUpper q hq) (hAGraph q hq)).continuousWithinAt
    · rintro z ⟨q,hq,rfl⟩
      have hSep : (G.path (A.conjugate.path q).im).re ≠ (A.conjugate.path q).re := by
        change (G.path (conj (A.path q)).im).re ≠ (conj (A.path q)).re
        rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
        exact hAGraph q hq
      have hF : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (A.conjugate.path q) ≠ 0 := by
        apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
        intro i he
        have h := congrArg Complex.im he
        change -(A.path q).im=0 at h
        linarith only [h,hAUpper q hq]
      exact (continuousAt_dysonGraphCountIntegrand_of_separated x ht E G hB hVel hM hF hSep).continuousWithinAt
  have hU := hCont U hUpperU hGraphU
  have hV := hCont V hUpperV hGraphV
  exact native_reflected_cauchy_reciprocity_finite hab hcd U V H
    (measurable_dysonGraphCountIntegrand x t E G) hU.1 hV.1 hU.2 hV.2 hUpperU hUpperV hNo

end
end AggarwalHuang
