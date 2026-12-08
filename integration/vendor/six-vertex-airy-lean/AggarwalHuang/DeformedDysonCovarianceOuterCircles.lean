import AggarwalHuang.DeformedDysonCovarianceCycleContour
import AggarwalHuang.OuterVerticalProductRegroup
import AggarwalHuang.DysonCovarianceOuterTransfer

/-! # The actual covariance as two original vertical lines and two outer circles -/
namespace AggarwalHuang
open Complex Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
noncomputable section

set_option maxHeartbeats 1000000

theorem integral_circle_pair_parameters (r : ℝ) (K : ℂ → ℂ → ℂ)
    (hI : Integrable (fun p : ℝ × ℝ =>
      (circleMap (0:ℂ) r p.1*I)*(circleMap (0:ℂ) r p.2*I)*
        K (circleMap (0:ℂ) r p.1) (circleMap (0:ℂ) r p.2))
      (((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))).prod
        (volume.restrict (Ioc 0 (2*Real.pi))))) :
    (∫ p : ℝ × ℝ,(circleMap (0:ℂ) r p.1*I)*(circleMap (0:ℂ) r p.2*I)*
        K (circleMap (0:ℂ) r p.1) (circleMap (0:ℂ) r p.2)
      ∂(((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))).prod
        (volume.restrict (Ioc 0 (2*Real.pi)))))=
      ∮ z₁ in C(0,r),∮ z₂ in C(0,r),K z₁ z₂ := by
  rw [integral_prod _ hI]
  unfold circleIntegral
  simp_rw [deriv_circleMap,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  apply integral_congr_ae
  exact ae_of_all _ fun θ => by
    change (∫ η in Ioc 0 (2*Real.pi),(circleMap (0:ℂ) r θ*I)*(circleMap (0:ℂ) r η*I)*
      K (circleMap (0:ℂ) r θ) (circleMap (0:ℂ) r η))=
      (circleMap (0:ℂ) r θ*I)*(∫ η in Ioc 0 (2*Real.pi),(circleMap (0:ℂ) r η*I)*
        K (circleMap (0:ℂ) r θ) (circleMap (0:ℂ) r η))
    rw [←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem deformedDysonCountCovariance_eq_vertical_outerCircles {n : ℕ} [Nonempty (Fin n)]
    {t r cR cL a b : ℝ} (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (hab : b ≤ a) :
    (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
        ∫ q : ℝ × ℝ,(∮ z₁ in C(0,r),∮ z₂ in C(0,r),
          dysonCovarianceGaussianOuterKernel x t a b (verticalLinePoint cR q.1)
            (verticalLinePoint cL q.2) z₁ z₂) ∂volume.prod volume := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let P := ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)
  let F (p : (ℝ × ℝ) × (ℝ × ℝ)) := dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r
    ((p.2.1,p.1.1),(p.2.2,p.1.2))
  have hOld := integrable_dysonCovarianceCycleFourPoleIntegrand ht hr hcR hcL x hInside hab
  change Integrable (dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r)
    ((volume.prod ν).prod (volume.prod ν)) at hOld
  have hFI : Integrable F ((ν.prod ν).prod (volume.prod volume)) :=
    integrable_outerVerticalRegroup volume ν volume ν hOld
  have hCov := deformedDysonCountCovariance_eq_separated_fourPole ht hr hcR hcL hx hInside hab
  change _=P*∫ p : (ℝ × ℝ) × (ℝ × ℝ),dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r p
    ∂((volume.prod ν).prod (volume.prod ν)) at hCov
  rw [integral_outerVerticalRegroup volume ν volume ν,
    integral_prod _ hFI,integral_integral_swap hFI] at hCov
  have hRSource (i : Fin n) : cR ≠ x i := ((le_abs_self _).trans_lt ((hInside i).trans hcR)).ne'
  have hLSource (i : Fin n) : cL ≠ x i := (hcL.trans (abs_lt.mp (hInside i)).1).ne
  have hWSource (c y : ℝ) (hc : ∀ i,c ≠ x i) (i : Fin n) : verticalLinePoint c y ≠ (x i:ℂ) := by
    intro he
    exact hc i (by simpa only [verticalLinePoint_re,Complex.ofReal_re] using congrArg Complex.re he)
  have hZSource (θ : ℝ) (i : Fin n) : circleMap (0:ℂ) r θ ≠ (x i:ℂ) := by
    intro he
    have hNorm : ‖circleMap (0:ℂ) r θ‖=r := by simp [abs_of_pos hr]
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hNorm
    exact (hInside i).ne hNorm
  have hPoint (p q : ℝ × ℝ) : F (p,q)=
      (circleMap (0:ℂ) r p.1*I)*(circleMap (0:ℂ) r p.2*I)*
        dysonCovarianceGaussianOuterKernel x t a b (verticalLinePoint cR q.1)
          (verticalLinePoint cL q.2) (circleMap (0:ℂ) r p.1) (circleMap (0:ℂ) r p.2) := by
    rw [dysonCovarianceGaussianOuterKernel_eq_phase x t a b _ _ _ _
      (hWSource cR q.1 hRSource) (hWSource cL q.2 hLSource) (hZSource p.1) (hZSource p.2)]
    rfl
  have hAE : (fun q : ℝ × ℝ => ∫ p : ℝ × ℝ,F (p,q) ∂ν.prod ν)=ᵐ[volume.prod volume]
      (fun q => ∮ z₁ in C(0,r),∮ z₂ in C(0,r),
        dysonCovarianceGaussianOuterKernel x t a b (verticalLinePoint cR q.1)
          (verticalLinePoint cL q.2) z₁ z₂) := by
    filter_upwards [hFI.prod_left_ae] with q hq
    have hEq : (fun p : ℝ × ℝ => F (p,q))=(fun p =>
      (circleMap (0:ℂ) r p.1*I)*(circleMap (0:ℂ) r p.2*I)*
        dysonCovarianceGaussianOuterKernel x t a b (verticalLinePoint cR q.1)
          (verticalLinePoint cL q.2) (circleMap (0:ℂ) r p.1) (circleMap (0:ℂ) r p.2)) :=
      funext fun p => hPoint p q
    rw [hEq] at hq ⊢
    exact integral_circle_pair_parameters r _ hq
  exact hCov.trans (congrArg (fun z : ℂ => P*z) (integral_congr_ae hAE))

end
end AggarwalHuang
