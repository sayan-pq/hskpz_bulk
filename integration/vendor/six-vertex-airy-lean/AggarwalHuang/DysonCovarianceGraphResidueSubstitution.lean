import AggarwalHuang.DysonCovarianceTwoRealSectors

/-!
# Native covariance contours after both two-pole deformations

The only geometric input to the substitution is almost-everywhere
avoidance of the diagonal and of the two descent graphs. Absolute
integrability is inherited from the genuine Gaussian four-variable
integral; it is not assumed for the deformed expression.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
noncomputable section

set_option maxHeartbeats 900000

theorem DysonContourArc.integral_integral_congr_ae_prod
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d) {K L : ℂ → ℂ → ℂ}
    (hEq : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      K (γ.path p.1) (δ.path p.2) = L (γ.path p.1) (δ.path p.2)) :
    γ.integral (fun z => δ.integral (fun w => K z w)) =
      γ.integral (fun z => δ.integral (fun w => L z w)) := by
  unfold DysonContourArc.integral
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hEq] with r hr
  congr 1
  apply integral_congr_ae
  filter_upwards [hr] with s hs
  rw [hs]

def dysonCovarianceGraphResidueOuterKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  ((t:ℂ)^2*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
    gaussianTwoPoleGraphResidueSum GA (dysonStartingPolynomial x) t a cR z₁ z₂*
    gaussianTwoPoleGraphResidueSum GB (dysonStartingPolynomial x) t b cL z₁ z₂

theorem dysonCovarianceTwoPoleOuterKernel_eq_graphResidues {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y, |(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y, ‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y, |(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y, ‖GB.velocity y‖ ≤ MB)
    {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hA₁ : (GA.path z₁.im).re ≠ z₁.re) (hA₂ : (GA.path z₂.im).re ≠ z₂.re)
    (hB₁ : (GB.path z₁.im).re ≠ z₁.re) (hB₂ : (GB.path z₂.im).re ≠ z₂.re)
    (hR₁ : cR ≠ z₁.re) (hR₂ : cR ≠ z₂.re)
    (hL₁ : cL ≠ z₁.re) (hL₂ : cL ≠ z₂.re) (h₁₂ : z₁ ≠ z₂) :
    dysonCovarianceTwoPoleOuterKernel x t a b cR cL z₁ z₂ =
      dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL z₁ z₂ := by
  dsimp only [dysonCovarianceTwoPoleOuterKernel,dysonCovarianceGraphResidueOuterKernel]
  rw [gaussianTwoPoleLineIntegral_eq_neg_I_graph GA hBA hVA hMA _ ht a cR z₁ z₂ hA₁ hA₂ hR₁ hR₂ h₁₂,
    gaussianTwoPoleLineIntegral_eq_neg_I_graph GB hBB hVB hMB _ ht b cL z₁ z₂ hB₁ hB₂ hL₁ hL₂ h₁₂]
  have hI : (-I:ℂ)*(-I) = -1 := by simp only [neg_mul,mul_neg,neg_neg,I_mul_I]
  calc
    _ = ((t:ℂ)^2*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹)*(-1)*((-I)*(-I))*
        (gaussianTwoPoleGraphResidueSum GA (dysonStartingPolynomial x) t a cR z₁ z₂*
          gaussianTwoPoleGraphResidueSum GB (dysonStartingPolynomial x) t b cL z₁ z₂) := by ring
    _ = _ := by rw [hI]; ring

/-- The undeformed two-pole outer kernel has genuine product `L¹`
on any two compact native arcs separated from the vertical lines. -/
theorem DysonContourArc.integrable_covarianceTwoPole_product
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E₁ E₂ : ℝ)
    {L U cR cL : ℝ} (hRight : U < cR) (hLeft : cL < L)
    (hγReal : ∀ r ∈ Icc a b, (γ.path r).re ∈ Icc L U)
    (hδReal : ∀ s ∈ Icc c d, (δ.path s).re ∈ Icc L U)
    (hγNodes : ∀ r ∈ Icc a b, ∀ i, γ.path r ≠ (x i:ℂ))
    (hδNodes : ∀ s ∈ Icc c d, ∀ i, δ.path s ≠ (x i:ℂ)) :
    Integrable (fun p : ℝ × ℝ => γ.velocity p.1*δ.velocity p.2*
      dysonCovarianceTwoPoleOuterKernel x t E₁ E₂ cR cL (γ.path p.1) (δ.path p.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  have hI := γ.integrable_covarianceGaussian_product hab hcd δ x ht E₁ E₂ hRight hLeft
    hγReal hδReal hγNodes hδNodes
  apply hI.integral_prod_left.congr
  exact ae_of_all _ fun p => by
    change (∫ q : ℝ × ℝ,γ.velocity p.1*δ.velocity p.2*
      dysonCovarianceGaussianOuterKernel x t E₁ E₂ (verticalLinePoint cR q.1)
        (verticalLinePoint cL q.2) (γ.path p.1) (δ.path p.2) ∂volume.prod volume) =
      γ.velocity p.1*δ.velocity p.2*
        dysonCovarianceTwoPoleOuterKernel x t E₁ E₂ cR cL (γ.path p.1) (δ.path p.2)
    rw [integral_const_mul]
    congr 1
    exact integral_covarianceGaussianOuterKernel_eq_twoPole_product x t E₁ E₂ cR cL
      (γ.path p.1) (δ.path p.2)

def DysonContourArc.AEAvoidsTwoGraphs {a b c d : ℝ}
    (γ : DysonContourArc a b) (δ : DysonContourArc c d) (GA GB : VerticalGraph) : Prop :=
  ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
    γ.path p.1 ≠ δ.path p.2 ∧
      (GA.path (γ.path p.1).im).re ≠ (γ.path p.1).re ∧
      (GA.path (δ.path p.2).im).re ≠ (δ.path p.2).re ∧
      (GB.path (γ.path p.1).im).re ≠ (γ.path p.1).re ∧
      (GB.path (δ.path p.2).im).re ≠ (δ.path p.2).re

/-- Both two-pole deformations hold inside the actual native double
integral. The displayed avoidance condition is the sole crossing input. -/
theorem DysonContourArc.covarianceTwoPole_graphResidue_substitution
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E₁ E₂ : ℝ)
    {L U cR cL : ℝ} (hRight : U < cR) (hLeft : cL < L)
    (hγReal : ∀ r ∈ Icc a b, (γ.path r).re ∈ Icc L U)
    (hδReal : ∀ s ∈ Icc c d, (δ.path s).re ∈ Icc L U)
    (hγNodes : ∀ r ∈ Icc a b, ∀ i, γ.path r ≠ (x i:ℂ))
    (hδNodes : ∀ s ∈ Icc c d, ∀ i, δ.path s ≠ (x i:ℂ))
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y, |(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y, ‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y, |(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y, ‖GB.velocity y‖ ≤ MB)
    (hAvoid : γ.AEAvoidsTwoGraphs δ GA GB) :
    let K := dysonCovarianceGraphResidueOuterKernel x GA GB t E₁ E₂ cR cL
    Integrable (fun p : ℝ × ℝ => γ.velocity p.1*δ.velocity p.2*K (γ.path p.1) (δ.path p.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) ∧
    IntervalIntegrable (fun r => γ.velocity r*δ.integral (fun w => K (γ.path r) w)) volume a b ∧
    γ.integral (fun z => δ.integral (fun w => dysonCovarianceTwoPoleOuterKernel x t E₁ E₂ cR cL z w)) =
      γ.integral (fun z => δ.integral (fun w => K z w)) := by
  intro K
  have hMem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      p ∈ Ioc a b ×ˢ Ioc c d := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨hr,hs⟩
  have hEq : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      dysonCovarianceTwoPoleOuterKernel x t E₁ E₂ cR cL (γ.path p.1) (δ.path p.2) =
        K (γ.path p.1) (δ.path p.2) := by
    filter_upwards [hAvoid,hMem] with p hp hpMem
    have hγ := hγReal p.1 ⟨hpMem.1.1.le,hpMem.1.2⟩
    have hδ := hδReal p.2 ⟨hpMem.2.1.le,hpMem.2.2⟩
    exact dysonCovarianceTwoPoleOuterKernel_eq_graphResidues x GA GB hBA hVA hMA hBB hVB hMB
      ht E₁ E₂ cR cL (γ.path p.1) (δ.path p.2) hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      (hγ.2.trans_lt hRight).ne' (hδ.2.trans_lt hRight).ne'
      (hLeft.trans_le hγ.1).ne (hLeft.trans_le hδ.1).ne hp.1
  have hI : Integrable (fun p : ℝ × ℝ => γ.velocity p.1*δ.velocity p.2*K (γ.path p.1) (δ.path p.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) :=
    (γ.integrable_covarianceTwoPole_product hab hcd δ x ht E₁ E₂ hRight hLeft
      hγReal hδReal hγNodes hδNodes).congr (hEq.mono fun p hp => by
        change γ.velocity p.1*δ.velocity p.2*
          dysonCovarianceTwoPoleOuterKernel x t E₁ E₂ cR cL (γ.path p.1) (δ.path p.2) =
          γ.velocity p.1*δ.velocity p.2*K (γ.path p.1) (δ.path p.2)
        rw [hp])
  exact ⟨hI,γ.intervalIntegrable_outer_of_product_integrable hab hcd δ K hI,
    γ.integral_integral_congr_ae_prod hab hcd δ hEq⟩

/-- The actual covariance is the difference of two real upper sectors
after both vertical lines have been moved to the specified descent
graphs. The two displayed AE conditions are genuine geometric inputs. -/
theorem deformedDysonCountCovariance_eq_two_real_graphResidue_sectors
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Γ₁ : DysonEnclosingContour a₁ b₁) (Γ₂ : DysonEnclosingContour a₂ b₂)
    (hΓ₁ : Γ₁.lower = Γ₁.upper.conjugate) (hΓ₂ : Γ₂.lower = Γ₂.upper.conjugate)
    {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ} (hx : StrictMono x)
    (hInside₁ : ∀ i, x i ∈ Ioo a₁ b₁) (hInside₂ : ∀ i, x i ∈ Ioo a₂ b₂)
    {t r cR cL a b L U : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hcR : r < cR) (hcL : cL < -r) (hCircle : ∀ i, |x i| < r) (hab : b ≤ a)
    (hRight : U < cR) (hLeft : cL < L)
    (hΓ₁Lower : ∀ s ∈ Icc a₁ b₁, (Γ₁.lower.path s).re ∈ Icc L U)
    (hΓ₁Upper : ∀ s ∈ Icc a₁ b₁, (Γ₁.upper.path s).re ∈ Icc L U)
    (hΓ₂Lower : ∀ s ∈ Icc a₂ b₂, (Γ₂.lower.path s).re ∈ Icc L U)
    (hΓ₂Upper : ∀ s ∈ Icc a₂ b₂, (Γ₂.upper.path s).re ∈ Icc L U)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y, |(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y, ‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y, |(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y, ‖GB.velocity y‖ ≤ MB)
    (hAvoidUU : Γ₁.upper.AEAvoidsTwoGraphs Γ₂.upper GA GB)
    (hAvoidUL : Γ₁.upper.AEAvoidsTwoGraphs Γ₂.lower GA GB) :
    let K := dysonCovarianceGraphResidueOuterKernel x GA GB t a b cR cL
    (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ) =
      ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
      ((2*(Γ₁.upper.integral (fun z₁ => Γ₂.upper.integral (fun z₂ => K z₁ z₂))-
        Γ₁.upper.integral (fun z₁ => Γ₂.lower.integral (fun z₂ => K z₁ z₂))).re:ℝ):ℂ) := by
  intro K
  have hΓ₁U (s : ℝ) (hs : s ∈ Icc a₁ b₁) (i : Fin n) : Γ₁.upper.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInside₁ i) Γ₁.upper_start Γ₁.upper_end
      (fun u hu => (Γ₁.upper_im_pos u hu).ne') ⟨s,hs,he⟩
  have hΓ₂U (s : ℝ) (hs : s ∈ Icc a₂ b₂) (i : Fin n) : Γ₂.upper.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInside₂ i) Γ₂.upper_start Γ₂.upper_end
      (fun u hu => (Γ₂.upper_im_pos u hu).ne') ⟨s,hs,he⟩
  have hΓ₂L (s : ℝ) (hs : s ∈ Icc a₂ b₂) (i : Fin n) : Γ₂.lower.path s ≠ (x i:ℂ) :=
    fun he => realNode_not_mem_arc (hInside₂ i) Γ₂.lower_start Γ₂.lower_end
      (fun u hu => (Γ₂.lower_im_neg u hu).ne) ⟨s,hs,he⟩
  have hUU := Γ₁.upper.covarianceTwoPole_graphResidue_substitution hab₁.le hab₂.le Γ₂.upper
    x ht a b hRight hLeft hΓ₁Upper hΓ₂Upper hΓ₁U hΓ₂U GA GB hBA hVA hMA hBB hVB hMB hAvoidUU
  have hUL := Γ₁.upper.covarianceTwoPole_graphResidue_substitution hab₁.le hab₂.le Γ₂.lower
    x ht a b hRight hLeft hΓ₁Upper hΓ₂Lower hΓ₁U hΓ₂L GA GB hBA hVA hMA hBB hVB hMB hAvoidUL
  have hCov := deformedDysonCountCovariance_eq_two_real_sectors hab₁ hab₂ Γ₁ Γ₂ hΓ₁ hΓ₂
    hx hInside₁ hInside₂ ht hr hcR hcL hCircle hab hRight hLeft
    hΓ₁Lower hΓ₁Upper hΓ₂Lower hΓ₂Upper
  change _ = _*((2*(Γ₁.upper.integral (fun z₁ => Γ₂.upper.integral (fun z₂ =>
      dysonCovarianceTwoPoleOuterKernel x t a b cR cL z₁ z₂))-
    Γ₁.upper.integral (fun z₁ => Γ₂.lower.integral (fun z₂ =>
      dysonCovarianceTwoPoleOuterKernel x t a b cR cL z₁ z₂))).re:ℝ):ℂ) at hCov
  rw [hUU.2.2,hUL.2.2] at hCov
  exact hCov

end
end AggarwalHuang
