import AggarwalHuang.DysonMorseFourPoleGeometry
import AggarwalHuang.FourPolePlanarAnnulusIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # The genuine four inverse-Morse rays have a uniform annulus integral -/

namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def dysonMorseFourPoleScale (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (p : FourPoleBoxPoint) : ℝ :=
  fourCyclePoleScale (dysonMorseRay G₁ d p.1.1) (dysonMorseRay G₂ e p.2.1)
    (dysonMorseRay G₂ (I*e) p.1.2) (dysonMorseRay G₁ (I*d) p.2.2)

def dysonMorseFourPoleDenominator (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (p : FourPoleBoxPoint) : ℂ :=
  let w₁ := dysonMorseRay G₁ d p.1.1
  let w₂ := dysonMorseRay G₂ e p.2.1
  let z₁ := dysonMorseRay G₂ (I*e) p.1.2
  let z₂ := dysonMorseRay G₁ (I*d) p.2.2
  (w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂)

def dysonMorseFourPoleNumerator (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (p : FourPoleBoxPoint) : ℂ :=
  deriv (dysonMorseRay G₁ d) p.1.1*deriv (dysonMorseRay G₂ e) p.2.1*
    deriv (dysonMorseRay G₂ (I*e)) p.1.2*deriv (dysonMorseRay G₁ (I*d)) p.2.2

def dysonMorseFourPoleKernel (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (p : FourPoleBoxPoint) : ℂ :=
  dysonMorseFourPoleNumerator G₁ G₂ d e p/dysonMorseFourPoleDenominator G₁ G₂ d e p

theorem measurable_dysonMorseFourPoleNumerator (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ) :
    Measurable (dysonMorseFourPoleNumerator G₁ G₂ d e) := by
  unfold dysonMorseFourPoleNumerator
  fun_prop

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
theorem continuousOn_dysonMorseFourPoleDenominator {S : Set FourPoleBoxPoint}
    (hS : S ⊆ fourPoleRealBox ρ) :
    ContinuousOn (dysonMorseFourPoleDenominator G₁ G₂ d e) S := by
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW₁ : ContinuousOn (fun p : FourPoleBoxPoint => dysonMorseRay G₁ d p.1.1) S := by
    intro p hp
    obtain ⟨V,hV,-⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      hdU hρ₁ (abs_le.mpr (hS hp).1.1)
    exact (hV.continuousAt.comp (f := fun q : FourPoleBoxPoint => q.1.1) (show ContinuousAt (fun q : FourPoleBoxPoint => q.1.1) p from continuous_fst.fst.continuousAt)).continuousWithinAt
  have hW₂ : ContinuousOn (fun p : FourPoleBoxPoint => dysonMorseRay G₂ e p.2.1) S := by
    intro p hp
    obtain ⟨V,hV,-⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      he hρ₂ (abs_le.mpr (hS hp).2.1)
    exact (hV.continuousAt.comp (f := fun q : FourPoleBoxPoint => q.2.1) (show ContinuousAt (fun q : FourPoleBoxPoint => q.2.1) p from continuous_snd.fst.continuousAt)).continuousWithinAt
  have hZ₁ : ContinuousOn (fun p : FourPoleBoxPoint => dysonMorseRay G₂ (I*e) p.1.2) S := by
    intro p hp
    obtain ⟨V,hV,-⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hIeU hρ₂ (abs_le.mpr (hS hp).1.2)
    exact (hV.continuousAt.comp (f := fun q : FourPoleBoxPoint => q.1.2) (show ContinuousAt (fun q : FourPoleBoxPoint => q.1.2) p from continuous_fst.snd.continuousAt)).continuousWithinAt
  have hZ₂ : ContinuousOn (fun p : FourPoleBoxPoint => dysonMorseRay G₁ (I*d) p.2.2) S := by
    intro p hp
    obtain ⟨V,hV,-⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      hIdU hρ₁ (abs_le.mpr (hS hp).2.2)
    exact (hV.continuousAt.comp (f := fun q : FourPoleBoxPoint => q.2.2) (show ContinuousAt (fun q : FourPoleBoxPoint => q.2.2) p from continuous_snd.snd.continuousAt)).continuousWithinAt
  exact (((hW₁.sub hZ₁).mul (hW₁.sub hZ₂)).mul (hW₂.sub hZ₁)).mul (hW₂.sub hZ₂)

set_option maxHeartbeats 2500000 in
theorem dysonMorse_fourPole_annulus_integrable_integral_le
    {r : ℝ} (hr : 0 < r) {S : Set FourPoleBoxPoint} (hS : MeasurableSet S)
    (hSBox : S ⊆ fourPoleRealBox ρ)
    (hScale : ∀ p ∈ S,r ≤ dysonMorseFourPoleScale G₁ G₂ d e p ∧
      dysonMorseFourPoleScale G₁ G₂ d e p ≤ 2*r) :
    IntegrableOn (dysonMorseFourPoleKernel G₁ G₂ d e) S fourPoleRealVolume ∧
      (∫ p in S,‖dysonMorseFourPoleKernel G₁ G₂ d e p‖ ∂fourPoleRealVolume) ≤ 4374000000 := by
  obtain ⟨a,b,c,f,h11,h12,h21,h22⟩ := exists_dysonMorse_fourPole_planar_majorants x ht hv₁ hv₂
    hMass₁ hMass₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  have hD := continuousOn_dysonMorseFourPoleDenominator x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂ hSBox
  have hK : AEStronglyMeasurable (dysonMorseFourPoleKernel G₁ G₂ d e) (fourPoleRealVolume.restrict S) :=
    ((measurable_dysonMorseFourPoleNumerator G₁ G₂ d e).aemeasurable.div
      (hD.aestronglyMeasurable hS).aemeasurable).aestronglyMeasurable
  have hSmall : S ⊆ fourPoleRealBox (4*r) := by
    intro p hp
    obtain ⟨hP,hQ,hP',hQ'⟩ := dysonMorse_fourPole_coordinates_le_scale x ht hv₁ hv₂ hMass₁ hMass₂
      G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ₁ hρ₂ p
      (abs_le.mpr (hSBox hp).1.1) (abs_le.mpr (hSBox hp).1.2)
      (abs_le.mpr (hSBox hp).2.1) (abs_le.mpr (hSBox hp).2.2)
    have hR := (hScale p hp).2
    dsimp only [dysonMorseFourPoleScale] at hR
    exact ⟨⟨abs_le.mp (hP.trans (by linarith only [hR])),abs_le.mp (hQ.trans (by linarith only [hR]))⟩,
      ⟨abs_le.mp (hP'.trans (by linarith only [hR])),abs_le.mp (hQ'.trans (by linarith only [hR]))⟩⟩
  apply integrableOn_fourPole_planar_annulus_and_integral_le hr hS hSmall _ hK a b 0 0 0 0 c f
  intro p hp hNe11 hNe12 hNe21 hNe22
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  obtain ⟨V₁,hV₁,hVB₁⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
    hdU hρ₁ (abs_le.mpr (hSBox hp).1.1)
  obtain ⟨V₂,hV₂,hVB₂⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
    he hρ₂ (abs_le.mpr (hSBox hp).2.1)
  obtain ⟨V₃,hV₃,hVB₃⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
    hIeU hρ₂ (abs_le.mpr (hSBox hp).1.2)
  obtain ⟨V₄,hV₄,hVB₄⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
    hIdU hρ₁ (abs_le.mpr (hSBox hp).2.2)
  have h := norm_fourPole_cycle_le_planar_six_pairs V₁ V₂ V₃ V₄
    (dysonMorseRay G₁ d p.1.1) (dysonMorseRay G₂ e p.2.1)
    (dysonMorseRay G₂ (I*e) p.1.2) (dysonMorseRay G₁ (I*d) p.2.2)
    p a b 0 0 0 0 c f hr (hScale p hp).1 hVB₁ hVB₂ hVB₃ hVB₄
    hNe11 hNe12 hNe21 hNe22 (h11 _ (hSBox hp).1.1 _ (hSBox hp).1.2)
    (by simpa only [sub_zero] using h12 _ (hSBox hp).1.1 _ (hSBox hp).2.2)
    (by simpa only [sub_zero] using h21 _ (hSBox hp).2.1 _ (hSBox hp).1.2)
    (h22 _ (hSBox hp).2.1 _ (hSBox hp).2.2)
  simpa only [dysonMorseFourPoleKernel,dysonMorseFourPoleNumerator,dysonMorseFourPoleDenominator,
    hV₁.deriv,hV₂.deriv,hV₃.deriv,hV₄.deriv] using h

end
end
end AggarwalHuang
