import AggarwalHuang.DeformedDysonCovarianceOuterCircles
import AggarwalHuang.DysonCovarianceEnclosingFubini
import AggarwalHuang.DysonVarianceTwoPoleCycle

/-!
# The actual covariance on two arbitrary native enclosing contours

The original circle formula is transferred before either vertical
integration is moved. All product integrability and all four signed
native pieces are proved from compact separation and Gaussian decay.
The two-pole functions are regular when their outer arguments coincide.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory ProbabilityTheory Metric
open SixVertexJams.Dyson
noncomputable section

set_option maxHeartbeats 1000000

theorem integral_covarianceGaussianOuterKernel_eq_twoPole_product {n : ℕ}
    (x : Fin n → ℝ) (t a b cR cL : ℝ) (z₁ z₂ : ℂ) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    (∫ q : ℝ × ℝ,dysonCovarianceGaussianOuterKernel x t a b (verticalLinePoint cR q.1)
      (verticalLinePoint cL q.2) z₁ z₂ ∂volume.prod volume)=
      (-(t:ℂ)^2*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
        gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t a cR z₁ z₂*
        gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t b cL z₁ z₂ := by
  intro Fa Fb
  let C := -(t:ℂ)^2*(Fb z₁)⁻¹*(Fa z₂)⁻¹
  have hEq : (fun q : ℝ × ℝ => dysonCovarianceGaussianOuterKernel x t a b (verticalLinePoint cR q.1)
      (verticalLinePoint cL q.2) z₁ z₂)=(fun q => C*
      ((Fa (verticalLinePoint cR q.1)/((verticalLinePoint cR q.1-z₁)*(verticalLinePoint cR q.1-z₂)))*
        (Fb (verticalLinePoint cL q.2)/((verticalLinePoint cL q.2-z₁)*(verticalLinePoint cL q.2-z₂))))) := by
    funext q
    dsimp only [dysonCovarianceGaussianOuterKernel,C,Fa,Fb]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hEq,integral_const_mul]
  have hProd := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun y : ℝ => Fa (verticalLinePoint cR y)/((verticalLinePoint cR y-z₁)*(verticalLinePoint cR y-z₂)))
    (fun y : ℝ => Fb (verticalLinePoint cL y)/((verticalLinePoint cL y-z₁)*(verticalLinePoint cL y-z₂)))
  have h := congrArg (fun z : ℂ => C*z) hProd
  change _=C*(gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t a cR z₁ z₂*
    gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t b cL z₁ z₂) at h
  exact h.trans (by dsimp only [C];ring)

theorem deformedDysonCountCovariance_eq_native_enclosing_twoPole
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Γ₁ : DysonEnclosingContour a₁ b₁) (Γ₂ : DysonEnclosingContour a₂ b₂)
    {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ} (hx : StrictMono x)
    (hInside₁ : ∀ i,x i ∈ Ioo a₁ b₁) (hInside₂ : ∀ i,x i ∈ Ioo a₂ b₂)
    {t r cR cL a b L U : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hcR : r < cR) (hcL : cL < -r) (hCircle : ∀ i,|x i| < r) (hab : b ≤ a)
    (hRight : U < cR) (hLeft : cL < L)
    (hΓ₁Lower : ∀ s ∈ Icc a₁ b₁,(Γ₁.lower.path s).re ∈ Icc L U)
    (hΓ₁Upper : ∀ s ∈ Icc a₁ b₁,(Γ₁.upper.path s).re ∈ Icc L U)
    (hΓ₂Lower : ∀ s ∈ Icc a₂ b₂,(Γ₂.lower.path s).re ∈ Icc L U)
    (hΓ₂Upper : ∀ s ∈ Icc a₂ b₂,(Γ₂.upper.path s).re ∈ Icc L U) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
      Γ₁.integral (fun z₁ => Γ₂.integral (fun z₂ =>
        (-(t:ℂ)^2*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
          gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t a cR z₁ z₂*
          gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t b cL z₁ z₂)) := by
  intro Fa Fb
  let K (q : ℝ × ℝ) (z₁ z₂ : ℂ) := dysonCovarianceGaussianOuterKernel x t a b
    (verticalLinePoint cR q.1) (verticalLinePoint cL q.2) z₁ z₂
  let P := ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)
  have hCircleSource (i : Fin n) : (x i:ℂ) ∈ ball (0:ℂ) r := by
    simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hCircle i
  have hB₁ : b₁ ≤ U := by
    have h := (hΓ₁Lower b₁ ⟨hab₁.le,le_rfl⟩).2
    rwa [Γ₁.lower_end,Complex.ofReal_re] at h
  have hB₂ : b₂ ≤ U := by
    have h := (hΓ₂Lower b₂ ⟨hab₂.le,le_rfl⟩).2
    rwa [Γ₂.lower_end,Complex.ofReal_re] at h
  have hOutsideR (y : ℝ) : verticalLinePoint cR y ∉ closedBall (0:ℂ) r := by
    intro hy
    have hNorm : ‖verticalLinePoint cR y‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hy
    have hRe := Complex.re_le_norm (verticalLinePoint cR y)
    rw [verticalLinePoint_re] at hRe
    linarith only [hNorm,hRe,hcR]
  have hOutsideL (y : ℝ) : verticalLinePoint cL y ∉ closedBall (0:ℂ) r := by
    intro hy
    have hNorm : ‖verticalLinePoint cL y‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hy
    have hRe := (neg_le_abs (verticalLinePoint cL y).re).trans (Complex.abs_re_le_norm _)
    rw [verticalLinePoint_re] at hRe
    linarith only [hNorm,hRe,hcL]
  have hTransfer (q : ℝ × ℝ) : Γ₁.integral (fun z₁ => Γ₂.integral (fun z₂ => K q z₁ z₂))=
      ∮ z₁ in C(0,r),∮ z₂ in C(0,r),K q z₁ z₂ :=
    enclosingContours_covarianceGaussianKernel_eq_circles hab₁ hab₂ Γ₁ Γ₂ hx hInside₁ hInside₂
      (by simpa only [verticalLinePoint_re] using hB₁.trans_lt hRight)
      (by simpa only [verticalLinePoint_re] using hB₂.trans_lt hRight)
      (fun s hs => by simpa only [verticalLinePoint_re] using hLeft.trans_le (hΓ₁Lower s hs).1)
      (fun s hs => by simpa only [verticalLinePoint_re] using hLeft.trans_le (hΓ₁Upper s hs).1)
      (fun s hs => by simpa only [verticalLinePoint_re] using hLeft.trans_le (hΓ₂Lower s hs).1)
      (fun s hs => by simpa only [verticalLinePoint_re] using hLeft.trans_le (hΓ₂Upper s hs).1)
      hr hCircleSource (hOutsideR q.1) (hOutsideL q.2) t a b
  have hFubini := Γ₁.integrable_and_integral_covarianceGaussian_swap hab₁.le hab₂.le Γ₂ x ht a b
    hInside₁ hInside₂ hRight hLeft hΓ₁Lower hΓ₁Upper hΓ₂Lower hΓ₂Upper
  have hCov := deformedDysonCountCovariance_eq_vertical_outerCircles ht hr hcR hcL hx hCircle hab
  have hEq : (fun z₁ => Γ₂.integral (fun z₂ => ∫ q : ℝ × ℝ,K q z₁ z₂ ∂volume.prod volume))=
      (fun z₁ => Γ₂.integral (fun z₂ =>
        (-(t:ℂ)^2*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
          gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t a cR z₁ z₂*
          gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t b cL z₁ z₂)) := by
    funext z₁
    apply congrArg Γ₂.integral
    funext z₂
    exact integral_covarianceGaussianOuterKernel_eq_twoPole_product x t a b cR cL z₁ z₂
  calc
    _ = P*(∫ q : ℝ × ℝ,(∮ z₁ in C(0,r),∮ z₂ in C(0,r),K q z₁ z₂) ∂volume.prod volume) := hCov
    _ = P*(∫ q : ℝ × ℝ,Γ₁.integral (fun z₁ => Γ₂.integral (fun z₂ => K q z₁ z₂)) ∂volume.prod volume) :=
      congrArg (fun z : ℂ => P*z) (integral_congr_ae (ae_of_all _ fun q => (hTransfer q).symm))
    _ = P*Γ₁.integral (fun z₁ => Γ₂.integral (fun z₂ => ∫ q : ℝ × ℝ,K q z₁ z₂ ∂volume.prod volume)) :=
      congrArg (fun z : ℂ => P*z) hFubini.2.symm
    _ = _ := by rw [hEq]

end
end AggarwalHuang
