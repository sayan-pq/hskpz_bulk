import AggarwalHuang.ColoredGaussianPairSliceAlgebra
import AggarwalHuang.DysonGraphCountSourceReflection

/-! # Exact four-sheet identity for the actual graph-count bare phase kernel -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def dysonGraphCountPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t b E : ℝ) (G : VerticalGraph)
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (f : Bool) (r : ℝ) : ℂ :=
  let z := positiveCurveExtension Z s₂ r
  dysonConjugateIf f ((deriv (finiteDysonPhase t b x) z)⁻¹)*
    dysonGraphCountIntegrand x t E G (dysonConjugateIf f z)

theorem dyson_graph_count_phase_four_slice_identity {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (Ecolor : ℝ) (WH WL : C(Ioi (0:ℝ),ℂ))
    (hHU : ∀ q, 0 < (WH q).im)
    (hHP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (WH q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hHE : Tendsto WH (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHHeight : Tendsto (fun q => (WH q).im) atTop atTop)
    (hLU : ∀ q, 0 < (WL q).im)
    (hLP : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (WL q) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hLE : Tendsto WL (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hLJ : ∀ q, t⁻¹ < dysonHeightMass x (WL q).re (WL q).im)
    (hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0))
    (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y, |(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y, ‖G.velocity y‖ ≤ M)
    (hReflect : ∀ y, G.path (-y) = conj (G.path y))
    (hVelReflect : ∀ y, 0 < y → G.velocity (-y) = -conj (G.velocity y))

    (b : ℝ) (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (f : Bool) (r : ℝ)
    (hAvoid : (G.path (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).im).re ≠
      (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).re) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) →
    dysonGraphCountPhaseKernel x t b Ecolor G Z s₂ f r=
      -(∫ q in Ioi (0:ℝ),dysonColoredGaussianPairPhaseKernel x t (dysonGraphEdge t x u v) b Ecolor
        WH Z s s₂ false f (q,r))+
      (∫ q in Ioi (0:ℝ),dysonColoredGaussianPairPhaseKernel x t (dysonGraphEdge t x u v) b Ecolor
        WL Z s s₂ false f (q,r))+
      (∫ q in Ioi (0:ℝ),dysonColoredGaussianPairPhaseKernel x t (dysonGraphEdge t x u v) b Ecolor
        WH Z s s₂ true f (q,r))-
      (∫ q in Ioi (0:ℝ),dysonColoredGaussianPairPhaseKernel x t (dysonGraphEdge t x u v) b Ecolor
        WL Z s s₂ true f (q,r)) := by
  intro DH DL s hHigh hLow
  let a := dysonGraphEdge t x u v
  let z := dysonConjugateIf f (positiveCurveExtension Z s₂ r)
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Ecolor
  let C := dysonColoredGaussianPairSliceFactor x t b Ecolor Z s₂ f r
  obtain ⟨-,-,-,-,hTransfer⟩ := dyson_descent_colored_doublePole_phase_transfer x ht hv hMass Ecolor
    WH WL hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight G hBound hVel hM hReflect hVelReflect
    z hAvoid hHigh hLow
  have hRaw : dysonGraphCountIntegrand x t Ecolor G z=(F z)⁻¹*
      (∫ y : ℝ,G.velocity y*(F (G.path y)/((G.path y-z)*(G.path y-z)))) := by
    dsimp only [dysonGraphCountIntegrand,F]
    rw [←integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole G hBound hVel hM
      (dysonStartingPolynomial x) ht Ecolor z hAvoid]
    simp only [pow_two]
  have hOuter : dysonGraphCountPhaseKernel x t b Ecolor G Z s₂ f r=
      C*(∫ y : ℝ,G.velocity y*(F (G.path y)/((G.path y-z)*(G.path y-z)))) := by
    dsimp only [dysonGraphCountPhaseKernel]
    rw [hRaw]
    dsimp only [C,dysonColoredGaussianPairSliceFactor,F,z]
    ring
  rw [hOuter,hTransfer]
  rw [dysonColoredGaussianPairPhaseKernel_false_slice,dysonColoredGaussianPairPhaseKernel_false_slice,
    dysonColoredGaussianPairPhaseKernel_true_slice,dysonColoredGaussianPairPhaseKernel_true_slice]
  simp only [map_sub]
  ring

end
end AggarwalHuang
