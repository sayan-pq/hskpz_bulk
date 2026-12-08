import AggarwalHuang.DysonExponentialCoreFarPhaseKernel
import AggarwalHuang.TinyCorePairMajorant

/-! # A source logarithmic bound for the true tiny-core, far-descent, far-ascent error -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3200000

theorem DysonDescentGraphPhaseData.exponential_core_far_phase_integrable_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ q,0 < (Z q).im)
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) (l e f g : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let r := dysonResidueRadialCutoff x u₁ v₁ P
    let T := Icc (-(r/30)) (r/30) ×ˢ (Ioi (100*(P^2)⁻¹) ×ˢ Ioi (100*(P^2)⁻¹))
    let K := dysonExponentialCoreFarPhaseKernel x t a b S (D.sheet l) Z
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g
    IntegrableOn K T ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) ∧
      (∫ p in T,‖K p‖ ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))) ≤
        (36*10^18:ℝ)*(Real.log P)^4 := by
  intro a b r T K
  let U := Ioi (100*(P^2)⁻¹) ×ˢ Ioi (100*(P^2)⁻¹)
  let V := Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹)
  let μ := (volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))
  let ν := ((volume : Measure ℝ).prod volume).restrict U
  let G := dysonColoredGaussianPairPhaseKernel x t a b b (D.sheet l) Z
    (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hR : 0 < r := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1
  obtain ⟨hFull,hFullBound⟩ := dyson_colored_gaussian_pair_far_phase_integrable_of_source x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift (D.sheet l) Z
    (D.sheet_upper l) hZUpper (D.sheet_phase l) hZPhase (D.sheet_endpoint l) hZEndpoint b (Or.inr rfl) e f
  have hSub : U ⊆ V := by
    intro p hp
    constructor <;> change (P^2)⁻¹ < _
    · have h := hp.1;change 100*(P^2)⁻¹ < p.1 at h;linarith only [h,hε]
    · have h := hp.2;change 100*(P^2)⁻¹ < p.2 at h;linarith only [h,hε]
  have hGI : Integrable G ν := hFull.mono_set hSub
  have hGB : (∫ p,‖G p‖ ∂ν) ≤ (36*10^18:ℝ)*(Real.log P)^4 := by
    have hMon := setIntegral_mono_set hFull.norm
      (ae_of_all _ (fun p => norm_nonneg (G p))) (ae_of_all _ fun _ hmem => hSub hmem)
    exact hMon.trans hFullBound
  have hKM : AEStronglyMeasurable K (μ.prod ν) :=
    (measurable_dysonExponentialCoreFarPhaseKernel x t a b S hDiff.continuous (D.sheet l) Z
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g).aestronglyMeasurable
  have hDom : ∀ᵐ p ∂μ.prod ν,‖K p‖ ≤ (12/r)*‖G p.2‖ := by
    have hAE : ∀ᵐ p ∂μ.prod ν,p ∈ T := by
      dsimp only [μ,ν,T,U]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Ioi.prod measurableSet_Ioi))
    filter_upwards [hAE] with p hp
    exact D.exponential_core_far_phase_kernel_bound (hv₂ := hv₂) (hMass₂ := hMass₂) k₁ k₂
      hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hShift hCenters S hDiff hDeriv hUpper hPhase
        Z hZUpper hZPhase l e f g p hp
  obtain ⟨hKI,hKB⟩ := tinyCore_pair_majorant_integrable_integral_norm_le hR hGI hKM hDom
  have hOut := And.intro hKI (hKB.trans hGB)
  simpa only [μ,ν,U,Measure.prod_restrict,IntegrableOn,T] using hOut

end
end AggarwalHuang
