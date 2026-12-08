import AggarwalHuang.DysonCovarianceTwoPoleConjugation

/-! # The actual covariance outer integral has two real upper sectors -/
namespace AggarwalHuang
open Complex Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 1000000

theorem DysonContourArc.intervalIntegrable_outer_covarianceTwoPole
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E₁ E₂ : ℝ)
    {L U cR cL : ℝ} (hRight : U < cR) (hLeft : cL < L)
    (hγReal : ∀ r ∈ Icc a b,(γ.path r).re ∈ Icc L U)
    (hδReal : ∀ s ∈ Icc c d,(δ.path s).re ∈ Icc L U)
    (hγNodes : ∀ r ∈ Icc a b,∀ i,γ.path r ≠ (x i:ℂ))
    (hδNodes : ∀ s ∈ Icc c d,∀ i,δ.path s ≠ (x i:ℂ)) :
    IntervalIntegrable (fun r => γ.velocity r*δ.integral (fun w =>
      dysonCovarianceTwoPoleOuterKernel x t E₁ E₂ cR cL (γ.path r) w)) volume a b := by
  let K (q : ℝ × ℝ) (z w : ℂ) := dysonCovarianceGaussianOuterKernel x t E₁ E₂
    (verticalLinePoint cR q.1) (verticalLinePoint cL q.2) z w
  have hI := γ.integrable_covarianceGaussian_product hab hcd δ x ht E₁ E₂ hRight hLeft
    hγReal hδReal hγNodes hδNodes
  have hRow := γ.intervalIntegrable_outer_product_measure_sections hab hcd δ (volume.prod volume) K hI
  convert hRow using 1
  funext r
  congr 1
  apply congrArg δ.integral
  funext w
  exact (integral_covarianceGaussianOuterKernel_eq_twoPole_product x t E₁ E₂ cR cL (γ.path r) w).symm

theorem DysonEnclosingContour.covarianceTwoPole_integral_eq_two_real_sectors
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (Γ : DysonEnclosingContour a b) (Δ : DysonEnclosingContour c d)
    (hΓ : Γ.lower=Γ.upper.conjugate) (hΔ : Δ.lower=Δ.upper.conjugate)
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E₁ E₂ : ℝ)
    (hInsideΓ : ∀ i,x i ∈ Ioo a b) (hInsideΔ : ∀ i,x i ∈ Ioo c d)
    {L U cR cL : ℝ} (hRight : U < cR) (hLeft : cL < L)
    (hΓLower : ∀ r ∈ Icc a b,(Γ.lower.path r).re ∈ Icc L U)
    (hΓUpper : ∀ r ∈ Icc a b,(Γ.upper.path r).re ∈ Icc L U)
    (hΔLower : ∀ s ∈ Icc c d,(Δ.lower.path s).re ∈ Icc L U)
    (hΔUpper : ∀ s ∈ Icc c d,(Δ.upper.path s).re ∈ Icc L U) :
    let K := dysonCovarianceTwoPoleOuterKernel x t E₁ E₂ cR cL
    Γ.integral (fun z => Δ.integral (fun w => K z w))=
      ((2*(Γ.upper.integral (fun z => Δ.upper.integral (fun w => K z w))-
        Γ.upper.integral (fun z => Δ.lower.integral (fun w => K z w))).re:ℝ):ℂ) := by
  intro K
  have hΓL (r : ℝ) (hr : r ∈ Icc a b) (i : Fin n) : Γ.lower.path r ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInsideΓ i) Γ.lower_start Γ.lower_end
      (fun u hu => (Γ.lower_im_neg u hu).ne) ⟨r,hr,he⟩
  have hΓU (r : ℝ) (hr : r ∈ Icc a b) (i : Fin n) : Γ.upper.path r ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInsideΓ i) Γ.upper_start Γ.upper_end
      (fun u hu => (Γ.upper_im_pos u hu).ne') ⟨r,hr,he⟩
  have hΔL (s : ℝ) (hs : s ∈ Icc c d) (i : Fin n) : Δ.lower.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInsideΔ i) Δ.lower_start Δ.lower_end
      (fun u hu => (Δ.lower_im_neg u hu).ne) ⟨s,hs,he⟩
  have hΔU (s : ℝ) (hs : s ∈ Icc c d) (i : Fin n) : Δ.upper.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInsideΔ i) Δ.upper_start Δ.upper_end
      (fun u hu => (Δ.upper_im_pos u hu).ne') ⟨s,hs,he⟩
  exact Γ.integral_integral_eq_two_real_sectors Δ hΓ hΔ K
    (dysonCovarianceTwoPoleOuterKernel_conj x t E₁ E₂ cR cL)
    (Γ.lower.intervalIntegrable_outer_covarianceTwoPole hab hcd Δ.lower x ht E₁ E₂ hRight hLeft hΓLower hΔLower hΓL hΔL)
    (Γ.lower.intervalIntegrable_outer_covarianceTwoPole hab hcd Δ.upper x ht E₁ E₂ hRight hLeft hΓLower hΔUpper hΓL hΔU)
    (Γ.upper.intervalIntegrable_outer_covarianceTwoPole hab hcd Δ.lower x ht E₁ E₂ hRight hLeft hΓUpper hΔLower hΓU hΔL)
    (Γ.upper.intervalIntegrable_outer_covarianceTwoPole hab hcd Δ.upper x ht E₁ E₂ hRight hLeft hΓUpper hΔUpper hΓU hΔU)


theorem deformedDysonCountCovariance_eq_two_real_sectors
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Γ₁ : DysonEnclosingContour a₁ b₁) (Γ₂ : DysonEnclosingContour a₂ b₂)
    (hΓ₁ : Γ₁.lower=Γ₁.upper.conjugate) (hΓ₂ : Γ₂.lower=Γ₂.upper.conjugate)
    {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ} (hx : StrictMono x)
    (hInside₁ : ∀ i,x i ∈ Ioo a₁ b₁) (hInside₂ : ∀ i,x i ∈ Ioo a₂ b₂)
    {t r cR cL a b L U : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hcR : r < cR) (hcL : cL < -r) (hCircle : ∀ i,|x i| < r) (hab : b ≤ a)
    (hRight : U < cR) (hLeft : cL < L)
    (hΓ₁Lower : ∀ s ∈ Icc a₁ b₁,(Γ₁.lower.path s).re ∈ Icc L U)
    (hΓ₁Upper : ∀ s ∈ Icc a₁ b₁,(Γ₁.upper.path s).re ∈ Icc L U)
    (hΓ₂Lower : ∀ s ∈ Icc a₂ b₂,(Γ₂.lower.path s).re ∈ Icc L U)
    (hΓ₂Upper : ∀ s ∈ Icc a₂ b₂,(Γ₂.upper.path s).re ∈ Icc L U) :
    let K := dysonCovarianceTwoPoleOuterKernel x t a b cR cL
    (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ)=
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
      ((2*(Γ₁.upper.integral (fun z₁ => Γ₂.upper.integral (fun z₂ => K z₁ z₂))-
        Γ₁.upper.integral (fun z₁ => Γ₂.lower.integral (fun z₂ => K z₁ z₂))).re:ℝ):ℂ) := by
  intro K
  let P := ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)
  have hCov := deformedDysonCountCovariance_eq_native_enclosing_twoPole hab₁ hab₂ Γ₁ Γ₂ hx hInside₁ hInside₂
    ht hr hcR hcL hCircle hab hRight hLeft hΓ₁Lower hΓ₁Upper hΓ₂Lower hΓ₂Upper
  change _=P*Γ₁.integral (fun z₁ => Γ₂.integral (fun z₂ => K z₁ z₂)) at hCov
  have hSector := Γ₁.covarianceTwoPole_integral_eq_two_real_sectors hab₁.le hab₂.le Γ₂ hΓ₁ hΓ₂ x ht a b
    hInside₁ hInside₂ hRight hLeft hΓ₁Lower hΓ₁Upper hΓ₂Lower hΓ₂Upper
  exact hCov.trans (congrArg (fun z : ℂ => P*z) hSector)

end
end AggarwalHuang
