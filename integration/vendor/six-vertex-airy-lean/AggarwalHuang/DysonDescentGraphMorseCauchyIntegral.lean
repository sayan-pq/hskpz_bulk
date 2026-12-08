import AggarwalHuang.DysonDescentGraphLocalMorse
import AggarwalHuang.DysonMorseUnsquaredPoleBoxIntegral
import AggarwalHuang.TwoParameterJacobian

/-! # Actual local descent-height Cauchy integrability from physical Morse rays -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonDescentGraphPhaseData.integrable_morse_height_image_cauchy {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁) (k₁ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| < 1/2)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    {K : ℝ} (hK : 0 < K) (hDirection : dysonSaddleHessian x u₁ v₁*d^2=(-K:ℂ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ) :
    let h := fun p : ℝ => (dysonMorseRay G₁ d p).im
    IntegrableOn (fun p : ℝ×ℝ => ‖D.graph.path p.1-dysonMorseRay G₂ (I*e) p.2‖⁻¹)
      ((h '' Ioo (-ρ) ρ) ×ˢ Icc (-ρ) ρ) ((volume : Measure ℝ).prod volume) := by
  intro h
  let J := Icc (-ρ) ρ
  let J₀ := Ioo (-ρ) ρ
  let W := dysonMorseRay G₁ d
  let Z := dysonMorseRay G₂ (I*e)
  let pole := curvedPoleBoxKernel W Z
  have hdUpper : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hHeightD (p : ℝ) (hp : p ∈ J₀) : HasDerivAt h (deriv h p) p := by
    obtain ⟨V,hD,_⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      hdUpper hρ₁ (abs_le.mpr ⟨hp.1.le,hp.2.le⟩)
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt p hD
    exact h.differentiableAt.hasDerivAt
  have hHeightBound (p : ℝ) (hp : p ∈ J₀) : |deriv h p| ≤ 3 := by
    obtain ⟨V,hD,hV⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      hdUpper hρ₁ (abs_le.mpr ⟨hp.1.le,hp.2.le⟩)
    have hHD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt p hD
    change HasDerivAt h V.im p at hHD
    rw [hHD.deriv]
    exact (Complex.abs_im_le_norm V).trans hV
  have hInj : InjOn h J₀ :=
    (D.injOn_morseRay_height k₁ hBand₁ hG₁ hSrc₁ hTarget₁ hK hDirection hdUpper hρ hρ₁).mono
      Ioo_subset_Icc_self
  have hBase := (dysonMorse_local_unsquared_poles_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters).1.1
  have hBase' : IntegrableOn pole (J ×ˢ J) ((volume : Measure ℝ).prod volume) := by
    simpa only [Measure.prod_restrict,pole,W,Z,J,IntegrableOn] using hBase
  have hPole : IntegrableOn pole (J₀ ×ˢ J) ((volume : Measure ℝ).prod volume) :=
    hBase'.mono_set (fun p hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2⟩)
  have hMeas : AEStronglyMeasurable (fun p : ℝ×ℝ => |deriv h p.1| *pole p)
      (((volume : Measure ℝ).prod volume).restrict (J₀ ×ˢ J)) :=
    ((measurable_deriv h).abs.comp measurable_fst).aestronglyMeasurable.mul hPole.aestronglyMeasurable
  have hDom : ∀ᵐ p : ℝ×ℝ ∂(((volume : Measure ℝ).prod volume).restrict (J₀ ×ˢ J)),
      ‖|deriv h p.1| *pole p‖ ≤ 3*pole p := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
    have hPole0 : 0 ≤ pole p := inv_nonneg.mpr (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) hPole0)]
    exact mul_le_mul_of_nonneg_right (hHeightBound p.1 hp.1) hPole0
  have hWeighted := (hPole.const_mul 3).mono' hMeas hDom
  let F := fun p : ℝ×ℝ => ‖D.graph.path p.1-Z p.2‖⁻¹
  have hPull : IntegrableOn (fun p : ℝ×ℝ => |deriv h p.1*1| • F (twoParameterMap h id p))
      (J₀ ×ˢ J) ((volume : Measure ℝ).prod volume) := by
    apply hWeighted.congr
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
    dsimp only [F,twoParameterMap,Prod.map_apply,id_eq,smul_eq_mul]
    rw [mul_one]
    have hAt := D.graph_path_morseRay_height k₁ hBand₁ hG₁ hSrc₁ hTarget₁ hK hDirection hdUpper hρ hρ₁
      (abs_le.mpr ⟨hp.1.1.le,hp.1.2.le⟩)
    change |deriv h p.1| *pole p=|deriv h p.1| *‖D.graph.path (h p.1)-Z p.2‖⁻¹
    rw [hAt]
    rfl
  have hImage := (integrableOn_twoParameter_image_iff h id (deriv h) (fun _ => 1)
    measurableSet_Ioo measurableSet_Icc hHeightD (fun _ _ => hasDerivAt_id _)
    hInj (injOn_id _) F).mpr hPull
  simpa only [image_id] using hImage

end
end AggarwalHuang
