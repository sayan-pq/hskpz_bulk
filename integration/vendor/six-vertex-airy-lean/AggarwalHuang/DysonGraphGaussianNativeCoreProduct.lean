import AggarwalHuang.VerticalGraphGaussianCoreProduct
import AggarwalHuang.DysonDescentGraphRadialCoreCauchyIntegral

/-! # Absolute Gaussian core products on the actual descent graph -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonDescentGraphPhaseData.colored_gaussian_native_core_product_integrable {m : ℕ}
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
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (k₂ : ℕ)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2)
    (hDirection₂ : dysonSaddleHessian x u₂ v₂*(I*e)^2=(K:ℂ))
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    {R : ℝ} (hR : 0 < R) (hSmall : ‖dysonSaddleHessian x u₂ v₂‖*R^2/2 ≤ K*ρ^2/2)
    (hDerivCont : Continuous (deriv S)) (Egraph Eden : ℝ)
    (hCollision : ∀ y : ℝ,∀ r ∈ Icc (-R) R,D.graph.path y=S r →
      y ∈ (fun p : ℝ => (dysonMorseRay G₁ d p).im) '' Ioo (-ρ) ρ) :
    ∀ e₁ f₁ : Bool,Integrable
      (dysonGraphColoredGaussianSinglePoleNativeProduct x t Egraph Eden D.graph S e₁ f₁)
      ((volume : Measure ℝ).prod (volume.restrict (Icc (-R) R))) := by
  let h := fun p : ℝ => (dysonMorseRay G₁ d p).im
  let O := h '' Ioo (-ρ) ρ
  have hdUpper : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hC : ContinuousOn h (Icc (-ρ) ρ) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
      hdUpper hρ₁ id continuous_id (fun _ hp => abs_le.mpr hp))
  have hInj := D.injOn_morseRay_height k₁ hBand₁ hG₁ hSrc₁ hTarget₁ hK hDirection hdUpper hρ hρ₁
  have hO : IsOpen O := isOpen_image_Ioo_of_continuousOn_injOn_Icc (neg_le_self hρ.le) hC hInj
  have hOB : Bornology.IsBounded O :=
    (isCompact_Icc.image_of_continuousOn hC).isBounded.subset (image_mono Ioo_subset_Icc_self)
  have hLocal := D.integrable_radial_core_height_image_cauchy x ht hv₁ hv₂ hMass₁ hMass₂ k₁ hBand₁
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hK hDirection hρ hρ₁ hρ₂ hCenters
    k₂ hBand₂ hDirection₂ S hS hUpper hPhase hR hSmall
  exact D.graph.gaussian_singlePole_native_core_integrable_of_local_cauchy x ht Egraph Eden
    D.bounded_re D.velocity_measurable D.velocity_bound D.reflection S hS hDerivCont
      (fun r _ => hUpper r) hO hOB hCollision hLocal

end
end AggarwalHuang
