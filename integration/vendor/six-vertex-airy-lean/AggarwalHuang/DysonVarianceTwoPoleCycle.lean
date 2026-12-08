import AggarwalHuang.DysonVarianceTwoPoleDeformation
import AggarwalHuang.DysonCovarianceCyclePhysicalIntegral
import AggarwalHuang.DysonSeparatedKernelIntegrability

/-! # The actual covariance cycle after its two vertical integrations -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

set_option maxHeartbeats 800000

def gaussianTwoPoleLineIntegral (p : Polynomial ℂ) (t E c : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ∫ y,gaussianInverseHeatIntegrand p t E (verticalLinePoint c y)/
    ((verticalLinePoint c y-z₁)*(verticalLinePoint c y-z₂))

def gaussianTwoPoleGraphResidueSum (G : VerticalGraph) (p : Polynomial ℂ)
    (t E c : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/
    ((G.path y-z₁)*(G.path y-z₂))))+
    (gaussianVerticalGraphPoleResidue G p t E c z₁-gaussianVerticalGraphPoleResidue G p t E c z₂)/(z₁-z₂)

theorem gaussianTwoPoleLineIntegral_eq_neg_I_graph (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : (G.path z₁.im).re ≠ z₁.re) (hz₂ : (G.path z₂.im).re ≠ z₂.re)
    (hc₁ : c ≠ z₁.re) (hc₂ : c ≠ z₂.re) (h₁₂ : z₁ ≠ z₂) :
    gaussianTwoPoleLineIntegral p t E c z₁ z₂=
      -I*gaussianTwoPoleGraphResidueSum G p t E c z₁ z₂ := by
  have h := integral_gaussian_verticalGraph_twoPole_sub_eq G hB hVel hM p ht E c z₁ z₂ hz₁ hz₂ hc₁ hc₂ h₁₂
  have hEq : I*gaussianTwoPoleLineIntegral p t E c z₁ z₂=
      gaussianTwoPoleGraphResidueSum G p t E c z₁ z₂ := by
    dsimp only [gaussianTwoPoleLineIntegral,gaussianTwoPoleGraphResidueSum]
    linear_combination h
  rw [←hEq]
  rw [neg_mul,←mul_assoc,I_mul_I,neg_one_mul,neg_neg]

def dysonCovarianceFixedTwoPoleCycle {n : ℕ} (x : Fin n → ℝ)
    (t a b cR cL : ℝ) (z₁ z₂ : ℂ) (q : ℝ × ℝ) : ℂ :=
  let w₁ := verticalLinePoint cR q.1
  let w₂ := verticalLinePoint cL q.2
  (z₁*I)*(z₂*I)*(-(t:ℂ)^2*
    Complex.exp (finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁+
      finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂)/
      ((w₁-z₁)*(w₂-z₂)*(w₁-z₂)*(w₂-z₁)))

theorem dysonCovarianceFixedTwoPoleCycle_eq_product {n : ℕ} (x : Fin n → ℝ)
    (t a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hR : ∀ i,cR ≠ x i) (hL : ∀ i,cL ≠ x i)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ)) (q : ℝ × ℝ) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    dysonCovarianceFixedTwoPoleCycle x t a b cR cL z₁ z₂ q=
      ((z₁*I)*(z₂*I)*(-(t:ℂ)^2)*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
        ((Fa (verticalLinePoint cR q.1)/((verticalLinePoint cR q.1-z₁)*(verticalLinePoint cR q.1-z₂)))*
          (Fb (verticalLinePoint cL q.2)/((verticalLinePoint cL q.2-z₁)*(verticalLinePoint cL q.2-z₂)))) := by
  intro Fa Fb
  have hW (c y : ℝ) (hc : ∀ i,c ≠ x i) (i : Fin n) : verticalLinePoint c y ≠ (x i:ℂ) := by
    intro he
    exact hc i (by simpa only [verticalLinePoint_re,Complex.ofReal_re] using congrArg Complex.re he)
  dsimp only [dysonCovarianceFixedTwoPoleCycle]
  rw [show finiteDysonPhase t a x (verticalLinePoint cR q.1)-finiteDysonPhase t b x z₁+
      finiteDysonPhase t b x (verticalLinePoint cL q.2)-finiteDysonPhase t a x z₂=
    (finiteDysonPhase t a x (verticalLinePoint cR q.1)-finiteDysonPhase t b x z₁)+
      (finiteDysonPhase t b x (verticalLinePoint cL q.2)-finiteDysonPhase t a x z₂) by ring,
    Complex.exp_add,exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a b (hW cR q.1 hR) hz₁,
    exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t b a (hW cL q.2 hL) hz₂]
  dsimp only [Fa,Fb]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem integrable_dysonCovarianceFixedTwoPoleCycle {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hR : ∀ i,cR ≠ x i) (hL : ∀ i,cL ≠ x i)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hR₁ : cR ≠ z₁.re) (hR₂ : cR ≠ z₂.re)
    (hL₁ : cL ≠ z₁.re) (hL₂ : cL ≠ z₂.re) (h₁₂ : z₁ ≠ z₂) :
    Integrable (dysonCovarianceFixedTwoPoleCycle x t a b cR cL z₁ z₂) (volume.prod volume) := by
  have hA := integrable_gaussian_vertical_twoPole (dysonStartingPolynomial x) ht a cR z₁ z₂ hR₁ hR₂ h₁₂
  have hB := integrable_gaussian_vertical_twoPole (dysonStartingPolynomial x) ht b cL z₁ z₂ hL₁ hL₂ h₁₂
  apply (hA.mul_prod hB).const_mul _ |>.congr
  exact ae_of_all _ fun q => (dysonCovarianceFixedTwoPoleCycle_eq_product x t a b cR cL z₁ z₂ hR hL hz₁ hz₂ q).symm

theorem integral_dysonCovarianceFixedTwoPoleCycle_eq_product {n : ℕ} (x : Fin n → ℝ)
    (t a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hR : ∀ i,cR ≠ x i) (hL : ∀ i,cL ≠ x i)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ)) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    (∫ q : ℝ × ℝ,dysonCovarianceFixedTwoPoleCycle x t a b cR cL z₁ z₂ q ∂volume.prod volume)=
      ((z₁*I)*(z₂*I)*(-(t:ℂ)^2)*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
        gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t a cR z₁ z₂*
        gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t b cL z₁ z₂ := by
  intro Fa Fb
  simp_rw [dysonCovarianceFixedTwoPoleCycle_eq_product x t a b cR cL z₁ z₂ hR hL hz₁ hz₂]
  rw [integral_const_mul]
  have hProd := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun y : ℝ => Fa (verticalLinePoint cR y)/((verticalLinePoint cR y-z₁)*(verticalLinePoint cR y-z₂)))
    (fun y : ℝ => Fb (verticalLinePoint cL y)/((verticalLinePoint cL y-z₁)*(verticalLinePoint cL y-z₂)))
  have h := congrArg (fun z : ℂ => ((z₁*I)*(z₂*I)*(-(t:ℂ)^2)*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*z) hProd
  change _=(((z₁*I)*(z₂*I)*(-(t:ℂ)^2)*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
    (gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t a cR z₁ z₂*
      gaussianTwoPoleLineIntegral (dysonStartingPolynomial x) t b cL z₁ z₂)) at h
  exact h.trans (by ring)


theorem integral_dysonCovarianceFixedTwoPoleCycle_eq_graphs {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hR : ∀ i,cR ≠ x i) (hL : ∀ i,cL ≠ x i)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hR₁ : cR ≠ z₁.re) (hR₂ : cR ≠ z₂.re)
    (hL₁ : cL ≠ z₁.re) (hL₂ : cL ≠ z₂.re) (h₁₂ : z₁ ≠ z₂)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (hA₁ : (GA.path z₁.im).re ≠ z₁.re) (hA₂ : (GA.path z₂.im).re ≠ z₂.re)
    (hB₁ : (GB.path z₁.im).re ≠ z₁.re) (hB₂ : (GB.path z₂.im).re ≠ z₂.re) :
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    (∫ q : ℝ × ℝ,dysonCovarianceFixedTwoPoleCycle x t a b cR cL z₁ z₂ q ∂volume.prod volume)=
      ((z₁*I)*(z₂*I)*(t:ℂ)^2*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
        gaussianTwoPoleGraphResidueSum GA (dysonStartingPolynomial x) t a cR z₁ z₂*
        gaussianTwoPoleGraphResidueSum GB (dysonStartingPolynomial x) t b cL z₁ z₂ := by
  intro Fa Fb
  rw [integral_dysonCovarianceFixedTwoPoleCycle_eq_product x t a b cR cL z₁ z₂ hR hL hz₁ hz₂,
    gaussianTwoPoleLineIntegral_eq_neg_I_graph GA hBA hVA hMA _ ht a cR z₁ z₂ hA₁ hA₂ hR₁ hR₂ h₁₂,
    gaussianTwoPoleLineIntegral_eq_neg_I_graph GB hBB hVB hMB _ ht b cL z₁ z₂ hB₁ hB₂ hL₁ hL₂ h₁₂]
  have hI : (-I:ℂ)*(-I) = -1 := by simp only [neg_mul,mul_neg,neg_neg,I_mul_I]
  calc
    _ = ((z₁*I)*(z₂*I)*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*(-(t:ℂ)^2)*((-I)*(-I))*
      (gaussianTwoPoleGraphResidueSum GA (dysonStartingPolynomial x) t a cR z₁ z₂*
        gaussianTwoPoleGraphResidueSum GB (dysonStartingPolynomial x) t b cL z₁ z₂) := by ring
    _ = _ := by rw [hI];ring

@[simp] theorem dysonCovarianceCycleFourPoleIntegrand_fixed_sections {n : ℕ}
    (x : Fin n → ℝ) (t a b cR cL r θ₁ θ₂ : ℝ) (q : ℝ × ℝ) :
    dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r ((q.1,θ₁),(q.2,θ₂))=
      dysonCovarianceFixedTwoPoleCycle x t a b cR cL (circleMap (0:ℂ) r θ₁) (circleMap (0:ℂ) r θ₂) q := rfl


theorem dysonCovarianceCycleFourPole_fixed_vertical_integral_eq_graphs {n : ℕ}
    (x : Fin n → ℝ) {t r cR cL : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hcR : r < cR) (hcL : cL < -r) (hInside : ∀ i,|x i| < r)
    (a b θ₁ θ₂ : ℝ) (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB) :
    let z₁ := circleMap (0:ℂ) r θ₁
    let z₂ := circleMap (0:ℂ) r θ₂
    let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    (GA.path z₁.im).re ≠ z₁.re → (GA.path z₂.im).re ≠ z₂.re →
    (GB.path z₁.im).re ≠ z₁.re → (GB.path z₂.im).re ≠ z₂.re → z₁ ≠ z₂ →
    Integrable (fun q : ℝ × ℝ => dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r
      ((q.1,θ₁),(q.2,θ₂))) (volume.prod volume) ∧
    (∫ q : ℝ × ℝ,dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r
      ((q.1,θ₁),(q.2,θ₂)) ∂volume.prod volume)=
      ((z₁*I)*(z₂*I)*(t:ℂ)^2*(Fb z₁)⁻¹*(Fa z₂)⁻¹)*
        gaussianTwoPoleGraphResidueSum GA (dysonStartingPolynomial x) t a cR z₁ z₂*
        gaussianTwoPoleGraphResidueSum GB (dysonStartingPolynomial x) t b cL z₁ z₂ := by
  intro z₁ z₂ Fa Fb hA₁ hA₂ hB₁ hB₂ h₁₂
  have hNorm (θ : ℝ) : ‖circleMap (0:ℂ) r θ‖=r := by simp [abs_of_pos hr]
  have hZSource (θ : ℝ) (i : Fin n) : circleMap (0:ℂ) r θ ≠ (x i:ℂ) := by
    intro he
    have hN := hNorm θ
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hN
    exact (hInside i).ne hN
  have hRe (θ : ℝ) : |(circleMap (0:ℂ) r θ).re| ≤ r :=
    (Complex.abs_re_le_norm _).trans_eq (hNorm θ)
  have hRSource (i : Fin n) : cR ≠ x i :=
    ((le_abs_self (x i)).trans_lt ((hInside i).trans hcR)).ne'
  have hLSource (i : Fin n) : cL ≠ x i :=
    (hcL.trans (abs_lt.mp (hInside i)).1).ne
  have hRZ (θ : ℝ) : cR ≠ (circleMap (0:ℂ) r θ).re :=
    ((le_abs_self _).trans_lt ((hRe θ).trans_lt hcR)).ne'
  have hLZ (θ : ℝ) : cL ≠ (circleMap (0:ℂ) r θ).re :=
    (hcL.trans_le (abs_le.mp (hRe θ)).1).ne
  exact ⟨integrable_dysonCovarianceFixedTwoPoleCycle x ht a b cR cL z₁ z₂ hRSource hLSource
      (hZSource θ₁) (hZSource θ₂) (hRZ θ₁) (hRZ θ₂) (hLZ θ₁) (hLZ θ₂) h₁₂,
    integral_dysonCovarianceFixedTwoPoleCycle_eq_graphs x ht a b cR cL z₁ z₂ hRSource hLSource
      (hZSource θ₁) (hZSource θ₂) (hRZ θ₁) (hRZ θ₂) (hLZ θ₁) (hLZ θ₂) h₁₂
      GA GB hBA hVA hMA hBB hVB hMB hA₁ hA₂ hB₁ hB₂⟩


end
end AggarwalHuang
