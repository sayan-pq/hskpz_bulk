import AggarwalHuang.ConjugatedFourPoleDomination
import AggarwalHuang.DysonMorseRayUpperAndAvoidance

/-! # All independently reflected local Morse cycles have the same logarithmic bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def dysonMorseFourSignedWeightedKernel (κ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (e₁ e₂ f₁ f₂ : Bool) (p : FourPoleBoxPoint) : ℂ :=
  dysonMorseFourGaussianWeight κ p*conjugatedFourPoleCycle
    (deriv (dysonMorseRay G₁ d) p.1.1) (deriv (dysonMorseRay G₂ e) p.2.1)
    (deriv (dysonMorseRay G₂ (I*e)) p.1.2) (deriv (dysonMorseRay G₁ (I*d)) p.2.2)
    (dysonMorseRay G₁ d p.1.1) (dysonMorseRay G₂ e p.2.1)
    (dysonMorseRay G₂ (I*e) p.1.2) (dysonMorseRay G₁ (I*d) p.2.2) e₁ e₂ f₁ f₂

section
variable {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)

include ht hv₁ hv₂ hMass₁ hMass₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
  hd hNear he hρ hρ₁ hρ₂ hCenters

omit hNear hρ hCenters in
theorem aestronglyMeasurable_dysonMorseFourSignedWeightedKernel
    (κ : ℝ) (e₁ e₂ f₁ f₂ : Bool) :
    AEStronglyMeasurable (dysonMorseFourSignedWeightedKernel κ G₁ G₂ d e e₁ e₂ f₁ f₂)
      (fourPoleRealVolume.restrict (fourPoleRealBox ρ)) := by
  let μ := fourPoleRealVolume.restrict (fourPoleRealBox ρ)
  have hBoxM := measurableSet_fourPoleRealBox ρ
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW₁ := continuousOn_dysonMorseRay_comp (S := fourPoleRealBox ρ) x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁
    (fun p : FourPoleBoxPoint => p.1.1) continuous_fst.fst (fun _ hp => abs_le.mpr hp.1.1)
  have hW₂ := continuousOn_dysonMorseRay_comp (S := fourPoleRealBox ρ) x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂
    (fun p : FourPoleBoxPoint => p.2.1) continuous_snd.fst (fun _ hp => abs_le.mpr hp.2.1)
  have hZ₁ := continuousOn_dysonMorseRay_comp (S := fourPoleRealBox ρ) x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂
    (fun p : FourPoleBoxPoint => p.1.2) continuous_fst.snd (fun _ hp => abs_le.mpr hp.1.2)
  have hZ₂ := continuousOn_dysonMorseRay_comp (S := fourPoleRealBox ρ) x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁
    (fun p : FourPoleBoxPoint => p.2.2) continuous_snd.snd (fun _ hp => abs_le.mpr hp.2.2)
  have hK := aemeasurable_conjugatedFourPoleCycle μ
    (((measurable_deriv (dysonMorseRay G₁ d)).comp measurable_fst.fst).aemeasurable)
    (((measurable_deriv (dysonMorseRay G₂ e)).comp measurable_snd.fst).aemeasurable)
    (((measurable_deriv (dysonMorseRay G₂ (I*e))).comp measurable_fst.snd).aemeasurable)
    (((measurable_deriv (dysonMorseRay G₁ (I*d))).comp measurable_snd.snd).aemeasurable)
    (hW₁.aestronglyMeasurable hBoxM).aemeasurable (hW₂.aestronglyMeasurable hBoxM).aemeasurable
    (hZ₁.aestronglyMeasurable hBoxM).aemeasurable (hZ₂.aestronglyMeasurable hBoxM).aemeasurable
    e₁ e₂ f₁ f₂
  exact ((measurable_dysonMorseFourGaussianWeight κ).aemeasurable.mul hK).aestronglyMeasurable

set_option maxHeartbeats 1200000 in
theorem ae_norm_dysonMorseFourSignedWeightedKernel_le
    (κ : ℝ) (e₁ e₂ f₁ f₂ : Bool) :
    ∀ᵐ p : FourPoleBoxPoint ∂fourPoleRealVolume.restrict (fourPoleRealBox ρ),
      ‖dysonMorseFourSignedWeightedKernel κ G₁ G₂ d e e₁ e₂ f₁ f₂ p‖ ≤
        ‖dysonMorseFourWeightedKernel κ G₁ G₂ d e p‖ := by
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  filter_upwards [ae_restrict_mem (measurableSet_fourPoleRealBox ρ),
    ae_dysonMorse_fourPole_ne x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂
      hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters] with p hp hNe
  have hWU₁ := im_dysonMorseRay_pos x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hρ₁ (abs_le.mpr hp.1.1)
  have hWU₂ := im_dysonMorseRay_pos x hv₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ (abs_le.mpr hp.2.1)
  have hZU₁ := im_dysonMorseRay_pos x hv₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂ (abs_le.mpr hp.1.2)
  have hZU₂ := im_dysonMorseRay_pos x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁ (abs_le.mpr hp.2.2)
  have h := norm_conjugatedFourPoleCycle_le
    (deriv (dysonMorseRay G₁ d) p.1.1) (deriv (dysonMorseRay G₂ e) p.2.1)
    (deriv (dysonMorseRay G₂ (I*e)) p.1.2) (deriv (dysonMorseRay G₁ (I*d)) p.2.2)
    (dysonMorseRay G₁ d p.1.1) (dysonMorseRay G₂ e p.2.1)
    (dysonMorseRay G₂ (I*e) p.1.2) (dysonMorseRay G₁ (I*d) p.2.2)
    hWU₁.le hWU₂.le hZU₁.le hZU₂.le hNe.1 hNe.2.1 hNe.2.2.1 hNe.2.2.2 e₁ e₂ f₁ f₂
  simpa only [dysonMorseFourSignedWeightedKernel,dysonMorseFourWeightedKernel,norm_mul,
    dysonMorseFourPoleKernel,dysonMorseFourPoleNumerator,dysonMorseFourPoleDenominator] using
    mul_le_mul_of_nonneg_left h (norm_nonneg (dysonMorseFourGaussianWeight κ p))

theorem dysonMorse_signed_fourPole_core_integrable_integral_le_log
    {κ P a b : ℝ} (hκ : 0 ≤ κ) (hP : 2 ≤ P)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hSep : (10000*P^10)⁻¹ ≤ |a-b|) (hOuter : 6*ρ ≤ 4*P)
    (e₁ e₂ f₁ f₂ : Bool) :
    IntegrableOn (dysonMorseFourSignedWeightedKernel κ G₁ G₂ d e e₁ e₂ f₁ f₂)
      (fourPoleRealBox ρ) fourPoleRealVolume ∧
      (∫ p in fourPoleRealBox ρ,‖dysonMorseFourSignedWeightedKernel κ G₁ G₂ d e e₁ e₂ f₁ f₂ p‖
        ∂fourPoleRealVolume) ≤ 288684000000*Real.log P := by
  obtain ⟨hI,hB⟩ := dysonMorse_fourPole_core_integrable_integral_le_log x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
    hκ hP hGraph₁ hGraph₂ hSep hOuter
  have hMeas := aestronglyMeasurable_dysonMorseFourSignedWeightedKernel x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂ κ e₁ e₂ f₁ f₂
  have hDom := ae_norm_dysonMorseFourSignedWeightedKernel_le x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters κ e₁ e₂ f₁ f₂
  have hIS := hI.norm.mono' hMeas hDom
  exact ⟨hIS,(integral_mono_ae hIS.norm hI.norm hDom).trans hB⟩

end
end
end AggarwalHuang
