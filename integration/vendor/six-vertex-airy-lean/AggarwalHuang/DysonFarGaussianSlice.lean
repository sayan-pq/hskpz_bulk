import AggarwalHuang.DysonBareGaussianPairKernel
import AggarwalHuang.HalfExponentialQuarticPoleMoment

/-! # Genuine fixed-far-ascent slices of the original colored Gaussian phase pair -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem dyson_colored_gaussian_pair_far_slice_integrable_of_source {m : ℕ}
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
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (rFar : ℝ) (hRFar : (P^2)⁻¹ < rFar) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ (E : ℝ),E=a ∨ E=b → ∀ e f : Bool,
      IntegrableOn (fun q => dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f (q,rFar)) (Ioi ((P^2)⁻¹)) ∧
      (∫ q in Ioi ((P^2)⁻¹),‖dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
        (stieltjesSpectralPoint u₂ v₂) e f (q,rFar)‖) ≤
          (6*10^15:ℝ)*(Real.log P)^3*halfExponentialQuarticPoleWeight rFar := by
  intro a b E hE e f
  let F := fun q => dysonColoredGaussianPairPhaseKernel x t a b E W Z (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂) e f (q,rFar)
  let C := (1000000000000:ℝ)*(Real.log P)^2*halfExponentialQuarticPoleWeight rFar
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε := inverse_square_phase_cutoff_mem hP1
  have hR0 : 0 < rFar := hε.1.trans hRFar
  have hC : 0 ≤ C := by
    have hWeight := halfExponentialQuarticPoleWeight_nonneg hR0.le
    dsimp only [C]
    positivity
  have hDom (qFar : ℝ) (hqFar : qFar ∈ Ioi ((P^2)⁻¹)) :
      ‖F qFar‖ ≤ C*halfExponentialQuarticPoleWeight qFar := by
    let q : Ioi (0:ℝ) := ⟨qFar,hε.1.trans hqFar⟩
    let r : Ioi (0:ℝ) := ⟨rFar,hR0⟩
    have hCut : (P^2)⁻¹ ≤ q.val+r.val := by
      change (P^2)⁻¹ ≤ qFar+rFar
      have hqFar' : (P^2)⁻¹ < qFar := hqFar
      linarith only [hqFar',hR0]
    have hPair := dyson_mixed_steep_reflected_gaussian_pole_pair_point_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      hBand₁ hBand₂ hP2 hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper hWPhase hZPhase
        hWEndpoint hZEndpoint q r hCut e f
    have hBound : ‖F qFar‖ ≤ 1000000000000*(Real.log P)^2*halfExponentialQuarticPoleWeight qFar*
        halfExponentialQuarticPoleWeight rFar := by
      dsimp only [F,dysonColoredGaussianPairPhaseKernel]
      rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop]
      rcases hE with hE|hE
      · subst E
        simpa only [a,b,q,r] using hPair.1
      · subst E
        simpa only [a,b,q,r] using hPair.2
    exact hBound.trans_eq (by dsimp only [C];ring)
  have hFM : Measurable F :=
    (measurable_dysonColoredGaussianPairPhaseKernel x t a b E W Z _ _ e f).comp
      (measurable_id.prodMk measurable_const)
  have hGI : IntegrableOn halfExponentialQuarticPoleWeight (Ioi ((P^2)⁻¹)) :=
    (halfExponentialQuarticPoleWeight_integrable_integral_le hε.1 hε.2).1
  have hMajor := hGI.const_mul C
  have hAE : ∀ᵐ q ∂volume.restrict (Ioi ((P^2)⁻¹)),‖F q‖ ≤ C*halfExponentialQuarticPoleWeight q :=
    (ae_restrict_mem measurableSet_Ioi).mono hDom
  have hFI : IntegrableOn F (Ioi ((P^2)⁻¹)) := hMajor.mono' hFM.aestronglyMeasurable hAE
  have hBound := integral_mono_ae hFI.norm hMajor hAE
  rw [integral_const_mul] at hBound
  have hMoment := mul_le_mul_of_nonneg_left (halfExponentialQuarticPoleWeight_integral_le_log hP2) hC
  refine ⟨hFI,hBound.trans (hMoment.trans_eq ?_)⟩
  dsimp only [C]
  ring

end
end AggarwalHuang
