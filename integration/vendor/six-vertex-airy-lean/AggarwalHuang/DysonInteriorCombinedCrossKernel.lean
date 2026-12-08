import AggarwalHuang.DysonCombinedCrossMeasurable

/-! # The combined mixed kernel inside its genuine exterior lines is independent of those lines -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def gaussianInteriorPoleResidue (G : VerticalGraph) (p : Polynomial ℂ) (t E : ℝ)
    (left : Bool) (z : ℂ) : ℂ :=
  (2*Real.pi*I:ℂ)*gaussianInverseHeatIntegrand p t E z*
    (verticalGraphCutValue G z-if left then 1 else 0)

def gaussianInteriorTwoPoleResidue (G : VerticalGraph) (p : Polynomial ℂ) (t E : ℝ)
    (left : Bool) (z w : ℂ) : ℂ :=
  (gaussianInteriorPoleResidue G p t E left z-gaussianInteriorPoleResidue G p t E left w)/(z-w)

def dysonInteriorCombinedCrossKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b : ℝ) (z w : ℂ) : ℂ :=
  let p := dysonStartingPolynomial x
  let Fa := gaussianInverseHeatIntegrand p t a
  let Fb := gaussianInverseHeatIntegrand p t b
  let pref := (t:ℂ)^2*(Fb z)⁻¹*(Fa w)⁻¹
  pref*gaussianTwoPoleGraphIntegral GA p t a z w*gaussianInteriorTwoPoleResidue GB p t b true z w+
    pref*gaussianInteriorTwoPoleResidue GA p t a false z w*gaussianTwoPoleGraphIntegral GB p t b z w

theorem dyson_combined_cross_eq_interior_of_exterior_lines {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z w : ℂ)
    (hRz : z.re ≤ cR) (hRw : w.re ≤ cR) (hLz : cL < z.re) (hLw : cL < w.re) :
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z w=
      dysonInteriorCombinedCrossKernel x GA GB t a b z w := by
  unfold dysonCovarianceCombinedCrossOuterKernel dysonCovarianceGraphResidueCrossOuterKernel
    dysonCovarianceResidueGraphCrossOuterKernel gaussianTwoPoleResidueDifference
    gaussianVerticalGraphPoleResidue dysonInteriorCombinedCrossKernel
    gaussianInteriorTwoPoleResidue gaussianInteriorPoleResidue
  simp only [if_pos hLz,if_pos hLw,if_neg (not_lt_of_ge hRz),if_neg (not_lt_of_ge hRw),
    if_true,Bool.false_eq_true,if_false,sub_zero,verticalGraphCutValue]

theorem measurable_gaussianInteriorPoleResidue (G : VerticalGraph) (p : Polynomial ℂ)
    (t E : ℝ) (left : Bool) : Measurable (gaussianInteriorPoleResidue G p t E left) := by
  exact (measurable_const.mul (differentiable_gaussianInverseHeatIntegrand p t E).continuous.measurable).mul
    ((measurable_verticalGraphCutValue G).sub measurable_const)

theorem measurable_gaussianInteriorTwoPoleResidue (G : VerticalGraph) (p : Polynomial ℂ)
    (t E : ℝ) (left : Bool) :
    Measurable (fun z : ℂ × ℂ => gaussianInteriorTwoPoleResidue G p t E left z.1 z.2) := by
  have h := measurable_gaussianInteriorPoleResidue G p t E left
  exact ((h.comp measurable_fst).sub (h.comp measurable_snd)).div (measurable_fst.sub measurable_snd)

theorem measurable_dysonInteriorCombinedCrossKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b : ℝ) :
    Measurable (fun z : ℂ × ℂ => dysonInteriorCombinedCrossKernel x GA GB t a b z.1 z.2) := by
  have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hPref : Measurable (fun z : ℂ × ℂ => (t:ℂ)^2*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z.1)⁻¹*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z.2)⁻¹) :=
    (measurable_const.mul (hFb.comp measurable_fst).inv).mul (hFa.comp measurable_snd).inv
  exact ((hPref.mul (measurable_gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a)).mul
    (measurable_gaussianInteriorTwoPoleResidue GB (dysonStartingPolynomial x) t b true)).add
      ((hPref.mul (measurable_gaussianInteriorTwoPoleResidue GA (dysonStartingPolynomial x) t a false)).mul
        (measurable_gaussianTwoPoleGraphIntegral GB (dysonStartingPolynomial x) t b))

end
end AggarwalHuang
