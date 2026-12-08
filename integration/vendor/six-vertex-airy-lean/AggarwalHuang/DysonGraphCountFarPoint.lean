import AggarwalHuang.DysonBareGaussianWholeSlice
import AggarwalHuang.DysonGraphCountPhaseIdentity
import AggarwalHuang.DysonFarAscentAvoidsDescentGraph
import AggarwalHuang.FourPhaseSliceIntegralBound

/-! # Actual graph-count bare kernels on every far ascent phase -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem dyson_graph_count_far_phase_norm_le_of_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)

    (WH WL : C(Ioi (0:ℝ),ℂ))
    (hHU : ∀ q,0 < (WH q).im)
    (hHP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (WH q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hHE : Tendsto WH (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hHHeight : Tendsto (fun q => (WH q).im) atTop atTop)
    (hLU : ∀ q,0 < (WL q).im)
    (hLP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (WL q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hLE : Tendsto WL (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hLJ : ∀ q,t⁻¹ < dysonHeightMass x (WL q).re (WL q).im)
    (hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0))
    (G : VerticalGraph) {B M : ℝ} (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (hReflect : ∀ y,G.path (-y)=conj (G.path y))
    (hVelReflect : ∀ y,0 < y → G.velocity (-y)= -conj (G.velocity y))
    (hReal : ∀ y,0 < y → (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
      (dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)).re)
    (hImag : ∀ y,0 < y → (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im=
      (dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)).im)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZU : ∀ r,0 < (Z r).im)
    (hZP : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (rFar : ℝ) (hFar : (P^2)⁻¹ < rFar) :
    let DH := dyson_high_descent_height_data x ht hv₁ hMass₁ WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv₁ hMass₁ WL hLU hLP hLE hLJ
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    EqOn G.path (positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s₁) (Ioi v₁) →
    EqOn G.path (lowerHeightCurvePath WL DL.1 DL.2.1 hLHeight s₁) (Ioo 0 v₁) →
    ∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ → ∀ f : Bool,
      ‖dysonGraphCountPhaseKernel x t (dysonGraphEdge t x u₂ v₂) E G Z s₂ f rFar‖ ≤
        (4*10^16:ℝ)*(Real.log P)^3*halfExponentialQuarticPoleWeight rFar := by
  intro DH DL s₁ s₂ hHigh hLow E hE f
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let Q := (P^2)⁻¹
  let F (W : C(Ioi (0:ℝ),ℂ)) (e : Bool) :=
    dysonColoredGaussianPairPhaseKernel x t a b E W Z s₁ s₂ e f
  let H := dysonGraphCountPhaseKernel x t b E G Z s₂ f
  let S := fun r : ℝ => -(∫ q in Ioi (0:ℝ),F WH false (q,r))+
    (∫ q in Ioi (0:ℝ),F WL false (q,r))+(∫ q in Ioi (0:ℝ),F WH true (q,r))-
    (∫ q in Ioi (0:ℝ),F WL true (q,r))
  have hPH := dyson_colored_gaussian_pair_whole_descent_far_slice_integrable_of_source x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift WH Z hHU hZU hHP hZP hHE hZE rFar hFar E hE
  have hPL := dyson_colored_gaussian_pair_whole_descent_far_slice_integrable_of_source x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift WL Z hLU hZU hLP hZP hLE hZE rFar hFar E hE
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hEq : H rFar=S rFar := by
    let r := rFar
    have hr : r ∈ Ioi Q := hFar
    have hr0 : 0 < r := hQ.trans hr
    let q : Ioi (0:ℝ) := ⟨r,hr0⟩
    have hZCrit : finiteDysonPhase t b x (Z q)=dysonCriticalPhase x ht b+(r:ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      exact hZP q
    have hAv := dyson_far_ascent_avoids_descent_graph x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
      hP1 hN hT hInv hA hAP hX ha hb hShift G hReal hImag hr.le (hZU q) hZCrit
    have hBase : (G.path (positiveCurveExtension Z s₂ r).im).re ≠ (positiveCurveExtension Z s₂ r).re := by
      rw [positiveCurveExtension_of_pos Z s₂ hr0]
      exact hAv
    have hAvoid : (G.path (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).re := by
      cases f <;> simpa [dysonConjugateIf,hReflect] using hBase
    exact dyson_graph_count_phase_four_slice_identity x ht hv₁ hMass₁ E WH WL
      hHU hHP hHE hHHeight hLU hLP hLE hLJ hLHeight G hBound hVel hM hReflect hVelReflect
      b Z s₂ f r hAvoid hHigh hLow
  change ‖H rFar‖ ≤ _
  rw [hEq]
  let A0 := ∫ q in Ioi (0:ℝ),F WH false (q,rFar)
  let A1 := ∫ q in Ioi (0:ℝ),F WL false (q,rFar)
  let A2 := ∫ q in Ioi (0:ℝ),F WH true (q,rFar)
  let A3 := ∫ q in Ioi (0:ℝ),F WL true (q,rFar)
  have hB0 : ‖A0‖ ≤ (10^16:ℝ)*(Real.log P)^3*halfExponentialQuarticPoleWeight rFar :=
    (norm_integral_le_integral_norm _).trans (hPH false f).2
  have hB1 : ‖A1‖ ≤ (10^16:ℝ)*(Real.log P)^3*halfExponentialQuarticPoleWeight rFar :=
    (norm_integral_le_integral_norm _).trans (hPL false f).2
  have hB2 : ‖A2‖ ≤ (10^16:ℝ)*(Real.log P)^3*halfExponentialQuarticPoleWeight rFar :=
    (norm_integral_le_integral_norm _).trans (hPH true f).2
  have hB3 : ‖A3‖ ≤ (10^16:ℝ)*(Real.log P)^3*halfExponentialQuarticPoleWeight rFar :=
    (norm_integral_le_integral_norm _).trans (hPL true f).2
  have hN0 : ‖-A0+A1‖ ≤ ‖A0‖+‖A1‖ := by simpa only [norm_neg] using norm_add_le (-A0) A1
  have hN1 := norm_add_le (-A0+A1) A2
  have hN2 := norm_sub_le (-A0+A1+A2) A3
  change ‖-A0+A1+A2-A3‖ ≤ _
  nlinarith only [hB0,hB1,hB2,hB3,hN0,hN1,hN2]

end
end AggarwalHuang
