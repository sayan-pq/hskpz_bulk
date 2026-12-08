import AggarwalHuang.DysonBandGlobalDescentVerticalGraph
import AggarwalHuang.DysonExpandedDescentPhaseIntegral

/-! # The constructed bounded descent graph retains its actual phase sheets -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

structure DysonDescentGraphPhaseData {m : ℕ} (x : Fin (m+1) → ℝ) (t u v : ℝ)
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) where
  high : C(Ioi (0:ℝ),ℂ)
  low : C(Ioi (0:ℝ),ℂ)
  high_upper : ∀ q,0 < (high q).im
  high_phase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (high q)=
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ)
  high_endpoint : Tendsto high (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v))
  high_height : Tendsto (fun q => (high q).im) atTop atTop
  low_upper : ∀ q,0 < (low q).im
  low_phase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (low q)=
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ)
  low_endpoint : Tendsto low (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v))
  low_mass : ∀ q,t⁻¹ < dysonHeightMass x (low q).re (low q).im
  low_height : Tendsto (fun q => (low q).im) atTop (𝓝 0)
  graph : VerticalGraph
  realBound : ℝ
  velocityBound : ℝ
  realBound_pos : 0 < realBound
  velocityBound_pos : 0 < velocityBound
  at_saddle : graph.path v=stieltjesSpectralPoint u v
  at_source : ∃ i : Fin (m+1),graph.path 0=(x i:ℂ)
  reflection : ∀ y,graph.path (-y)=conj (graph.path y)
  velocity_reflection : ∀ y,0 < y → graph.velocity (-y)= -conj (graph.velocity y)
  phase : ∀ y,0 < y →
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (graph.path y)).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (graph.path y)).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re
  bounded_re : ∀ y,|(graph.path y).re| ≤ realBound
  velocity_measurable : AEStronglyMeasurable graph.velocity volume
  velocity_bound : ∀ y,‖graph.velocity y‖ ≤ velocityBound
  high_path :
    let DH := dyson_high_descent_height_data x ht hv hMass high high_upper high_phase high_endpoint high_height
    EqOn graph.path (positiveHeightCurvePath high DH.1 DH.2.1 high_height (stieltjesSpectralPoint u v)) (Ioi v)
  low_path :
    let DL := dyson_low_descent_height_data x ht hv hMass low low_upper low_phase low_endpoint low_mass
    EqOn graph.path (lowerHeightCurvePath low DL.1 DL.2.1 low_height (stieltjesSpectralPoint u v)) (Ioo 0 v)

theorem nonempty_dysonDescentGraphPhaseData_of_band {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) :
    Nonempty (DysonDescentGraphPhaseData x t u v ht hv hMass) := by
  let s := stieltjesSpectralPoint u v
  obtain ⟨WH,hHU,hHP,-,hHE,hHHeight,-,-⟩ :=
    exists_dyson_band_global_descent_to_imaginary_infinity x ht hv hMass k hBand
  obtain ⟨WL,i,ζ,hLU,hLP,-,hLE,hLJ,-,hNode,-,-,hSourceVelocity⟩ :=
    exists_dyson_band_global_low_descent_with_end_velocity x ht hv hMass k hBand
  have hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_im, Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp hNode
  obtain ⟨τ,-,hCommon⟩ := exists_dyson_common_descent_saddle_heightVelocity_limit x ht hv hMass
  obtain ⟨G,hGP,hGV,hZero,hAt,hSym,hImage,B,M,hB,hM,hReal,hMeas,hVel⟩ :=
    exists_dyson_descent_verticalGraph_of_phase_sheets x ht hv hMass WH WL hHU hHP hHE hHHeight
      hLU hLP hLE hLJ hLHeight i hNode (ζ/(ζ.im:ℂ)) τ hSourceVelocity
      (hCommon WH hHP hHE) (hCommon WL hLP hLE)
  let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
  let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
  have hHighPath : EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s) (Ioi v) := by
    intro y hy
    rw [hGP,reflectedUpperHeightPath_nonneg _ (hv.le.trans hy.le),positiveHeightGluedPath,if_neg (not_le.mpr hy)]
  have hLowPath : EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s) (Ioo 0 v) := by
    intro y hy
    rw [hGP,reflectedUpperHeightPath_nonneg _ hy.1.le,positiveHeightGluedPath,if_pos hy.2.le]
    exact lowerHeightSourceExtension_of_pos WL DL.1 DL.2.1 hLHeight s (x i:ℂ) hy.1
  have hVelSym (y : ℝ) (hy : 0 < y) : G.velocity (-y)= -conj (G.velocity y) := by
    rw [hGV,reflectedUpperHeightVelocity_neg _ (neg_neg_of_pos hy),neg_neg,
      reflectedUpperHeightVelocity_nonneg _ hy.le]
  exact ⟨{
    high := WH,low := WL,high_upper := hHU,high_phase := hHP,high_endpoint := hHE,high_height := hHHeight
    low_upper := hLU,low_phase := hLP,low_endpoint := hLE,low_mass := hLJ,low_height := hLHeight
    graph := G,realBound := B,velocityBound := M,realBound_pos := hB,velocityBound_pos := hM
    at_saddle := hAt,at_source := ⟨i,hZero⟩,reflection := hSym,velocity_reflection := hVelSym
    phase := hImage,bounded_re := hReal,velocity_measurable := hMeas,velocity_bound := hVel
    high_path := hHighPath,low_path := hLowPath }⟩

namespace DysonDescentGraphPhaseData

variable {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
  {hMass : dysonHeightMass x u v=t⁻¹}

def sheet (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (l : Bool) : C(Ioi (0:ℝ),ℂ) :=
  dysonDescentPhaseSheet D.high D.low l

theorem sheet_upper (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (l : Bool) :
    ∀ q,0 < (D.sheet l q).im := by cases l;exact D.high_upper;exact D.low_upper

theorem sheet_phase (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (l : Bool) :
    ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (D.sheet l q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ) := by
  cases l;exact D.high_phase;exact D.low_phase

theorem sheet_endpoint (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (l : Bool) :
    Tendsto (D.sheet l) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)) := by
  cases l;exact D.high_endpoint;exact D.low_endpoint

theorem twoPole_phase_expansion (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (z₁ z₂ : ℂ) (f₁ f₂ : Bool)
    (hAvoid₁ : (D.graph.path (dysonConjugateIf f₁ z₁).im).re ≠ (dysonConjugateIf f₁ z₁).re)
    (hAvoid₂ : (D.graph.path (dysonConjugateIf f₂ z₂).im).re ≠ (dysonConjugateIf f₂ z₂).re)
    (h₁₂ : dysonConjugateIf f₁ z₁ ≠ dysonConjugateIf f₂ z₂) :
    (∫ y,D.graph.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u v) (D.graph.path y)/
        ((D.graph.path y-dysonConjugateIf f₁ z₁)*(D.graph.path y-dysonConjugateIf f₂ z₂))))=
      dysonExpandedDescentTwoPolePhaseIntegral x t u v D.high D.low z₁ z₂ f₁ f₂ := by
  exact dyson_descent_twoPole_expanded_phase_transfer x ht hv hMass D.high D.low
    D.high_upper D.high_phase D.high_endpoint D.high_height D.low_upper D.low_phase D.low_endpoint
    D.low_mass D.low_height D.graph D.bounded_re D.velocity_measurable D.velocity_bound D.reflection
    D.velocity_reflection z₁ z₂ f₁ f₂ hAvoid₁ hAvoid₂ h₁₂ D.high_path D.low_path

end DysonDescentGraphPhaseData
end
end AggarwalHuang
