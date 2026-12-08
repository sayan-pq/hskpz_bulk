import AggarwalHuang.DysonMorseCycleAnnulusIntegral
import AggarwalHuang.DysonMorseCyclePhaseWeight

/-! # The phase-weighted actual Morse cycle has a uniform annulus bound -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def dysonMorseFourGaussianWeight (κ : ℝ) (p : FourPoleBoxPoint) : ℂ :=
  Complex.exp (((-κ*(p.1.1^2+p.1.2^2+p.2.1^2+p.2.2^2)/2:ℝ):ℂ))

theorem measurable_dysonMorseFourGaussianWeight (κ : ℝ) :
    Measurable (dysonMorseFourGaussianWeight κ) := by
  unfold dysonMorseFourGaussianWeight
  fun_prop

theorem norm_dysonMorseFourGaussianWeight_le_one {κ : ℝ} (hκ : 0 ≤ κ) (p : FourPoleBoxPoint) :
    ‖dysonMorseFourGaussianWeight κ p‖ ≤ 1 := by
  rw [dysonMorseFourGaussianWeight,Complex.norm_exp,Complex.ofReal_re]
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (by positivity)) (by norm_num)

def dysonMorseFourWeightedKernel (κ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (p : FourPoleBoxPoint) : ℂ :=
  dysonMorseFourGaussianWeight κ p*dysonMorseFourPoleKernel G₁ G₂ d e p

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

theorem dysonMorse_fourPole_weighted_annulus_integrable_integral_le
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) {S : Set FourPoleBoxPoint} (hS : MeasurableSet S)
    (hSBox : S ⊆ fourPoleRealBox ρ)
    (hScale : ∀ p ∈ S,r ≤ dysonMorseFourPoleScale G₁ G₂ d e p ∧
      dysonMorseFourPoleScale G₁ G₂ d e p ≤ 2*r) :
    IntegrableOn (dysonMorseFourWeightedKernel κ G₁ G₂ d e) S fourPoleRealVolume ∧
      (∫ p in S,‖dysonMorseFourWeightedKernel κ G₁ G₂ d e p‖ ∂fourPoleRealVolume) ≤ 4374000000 := by
  obtain ⟨hI,hB⟩ := dysonMorse_fourPole_annulus_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters hr hS hSBox hScale
  have hDom (p : FourPoleBoxPoint) :
      ‖dysonMorseFourWeightedKernel κ G₁ G₂ d e p‖ ≤ ‖dysonMorseFourPoleKernel G₁ G₂ d e p‖ := by
    rw [dysonMorseFourWeightedKernel,norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_dysonMorseFourGaussianWeight_le_one hκ p) (norm_nonneg _)).trans_eq (one_mul _)
  have hMeas : AEStronglyMeasurable (dysonMorseFourWeightedKernel κ G₁ G₂ d e)
      (fourPoleRealVolume.restrict S) :=
    (measurable_dysonMorseFourGaussianWeight κ).aestronglyMeasurable.mul hI.aestronglyMeasurable
  have hIW : IntegrableOn (dysonMorseFourWeightedKernel κ G₁ G₂ d e) S fourPoleRealVolume :=
    hI.norm.mono' hMeas (ae_of_all _ hDom)
  exact ⟨hIW,(integral_mono_ae hIW.norm hI.norm (ae_of_all _ hDom)).trans hB⟩

end
end
end AggarwalHuang
