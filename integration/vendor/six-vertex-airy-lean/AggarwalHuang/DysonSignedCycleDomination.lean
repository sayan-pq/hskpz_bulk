import AggarwalHuang.ConjugatedFourPoleDomination

/-! # Independent reflected phase cycles are dominated by the actual upper cycle -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

set_option maxHeartbeats 800000 in
theorem norm_dysonSignedSteepPhaseCycle_le_upper {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (e₁ e₂ f₁ f₂ : Bool) (p : (ℝ×ℝ)×(ℝ×ℝ))
    (hp : p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0))
    (hNe : positiveCurveExtension W₁ sₐ p.1.1 ≠ positiveCurveExtension Z₁ sᵦ p.1.2 ∧
      positiveCurveExtension W₁ sₐ p.1.1 ≠ positiveCurveExtension Z₂ sₐ p.2.2 ∧
      positiveCurveExtension W₂ sᵦ p.2.1 ≠ positiveCurveExtension Z₁ sᵦ p.1.2 ∧
      positiveCurveExtension W₂ sᵦ p.2.1 ≠ positiveCurveExtension Z₂ sₐ p.2.2) :
    ‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂ p‖ ≤
      ‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ := by
  let w₁ := positiveCurveExtension W₁ sₐ p.1.1
  let w₂ := positiveCurveExtension W₂ sᵦ p.2.1
  let z₁ := positiveCurveExtension Z₁ sᵦ p.1.2
  let z₂ := positiveCurveExtension Z₂ sₐ p.2.2
  let A₁ := -(deriv (finiteDysonPhase t a x) w₁)⁻¹
  let A₂ := -(deriv (finiteDysonPhase t b x) w₂)⁻¹
  let B₁ := (deriv (finiteDysonPhase t b x) z₁)⁻¹
  let B₂ := (deriv (finiteDysonPhase t a x) z₂)⁻¹
  have hw₁ : 0 < w₁.im := by dsimp only [w₁];rw [positiveCurveExtension_of_pos W₁ sₐ hp.1.1];exact hWU₁ _
  have hw₂ : 0 < w₂.im := by dsimp only [w₂];rw [positiveCurveExtension_of_pos W₂ sᵦ hp.2.1];exact hWU₂ _
  have hz₁ : 0 < z₁.im := by dsimp only [z₁];rw [positiveCurveExtension_of_pos Z₁ sᵦ hp.1.2];exact hZU₁ _
  have hz₂ : 0 < z₂.im := by dsimp only [z₂];rw [positiveCurveExtension_of_pos Z₂ sₐ hp.2.2];exact hZU₂ _
  have hRaw := norm_conjugatedFourPoleCycle_le A₁ A₂ B₁ B₂ w₁ w₂ z₁ z₂
    hw₁.le hw₂.le hz₁.le hz₂.le hNe.1 hNe.2.1 hNe.2.2.1 hNe.2.2.2 e₁ e₂ f₁ f₂
  let E := Complex.exp (finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁+
    finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂)
  have hExp := norm_conjugated_finiteDysonPhase_weight_eq x t a b hw₁ hw₂ hz₁ hz₂ e₁ e₂ f₁ f₂
  have hNS : ‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂ p‖=
      ‖E‖*‖conjugatedFourPoleCycle A₁ A₂ B₁ B₂ w₁ w₂ z₁ z₂ e₁ e₂ f₁ f₂‖ := by
    unfold dysonSignedSteepPhaseCycle
    rw [norm_div,norm_mul,hExp]
    dsimp only [E,A₁,A₂,B₁,B₂,w₁,w₂,z₁,z₂,dysonSignedSteepPhaseCycleGradientFactor,conjugatedFourPoleCycle]
    simp only [norm_div,norm_mul]
    ring
  have hNU : ‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖=
      ‖E‖*‖A₁*A₂*B₁*B₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ := by
    have he : finiteDysonPhase t a x w₁+finiteDysonPhase t b x w₂-
        finiteDysonPhase t b x z₁-finiteDysonPhase t a x z₂=
        finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁+
        finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂ := by ring
    unfold dysonSteepPhaseCycle
    change ‖dysonSteepPhaseCycleGradientFactor x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p*
      Complex.exp (finiteDysonPhase t a x w₁+finiteDysonPhase t b x w₂-
        finiteDysonPhase t b x z₁-finiteDysonPhase t a x z₂)/_‖= _
    rw [he]
    dsimp only [E,A₁,A₂,B₁,B₂,w₁,w₂,z₁,z₂,dysonSteepPhaseCycleGradientFactor]
    simp only [norm_div,norm_mul]
    ring
  rw [hNS,hNU]
  exact mul_le_mul_of_nonneg_left hRaw (norm_nonneg E)

theorem integrable_and_integral_norm_dysonSignedSteepPhaseCycle_le_upper {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (μ : Measure ((ℝ×ℝ)×(ℝ×ℝ))) (e₁ e₂ f₁ f₂ : Bool)
    (hPos : ∀ᵐ p ∂μ,p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0))
    (hNe : ∀ᵐ p ∂μ,
      positiveCurveExtension W₁ sₐ p.1.1 ≠ positiveCurveExtension Z₁ sᵦ p.1.2 ∧
      positiveCurveExtension W₁ sₐ p.1.1 ≠ positiveCurveExtension Z₂ sₐ p.2.2 ∧
      positiveCurveExtension W₂ sᵦ p.2.1 ≠ positiveCurveExtension Z₁ sᵦ p.1.2 ∧
      positiveCurveExtension W₂ sᵦ p.2.1 ≠ positiveCurveExtension Z₂ sₐ p.2.2)
    (hI : Integrable (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ) μ) :
    Integrable (dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂) μ ∧
      (∫ p,‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂ p‖ ∂μ) ≤
        (∫ p,‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ∂μ) ∧
      ‖∫ p,dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂ p ∂μ‖ ≤
        (∫ p,‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ∂μ) := by
  have hDom : ∀ᵐ p ∂μ,
      ‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂ p‖ ≤
        ‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ := by
    filter_upwards [hPos,hNe] with p hp hne
    exact norm_dysonSignedSteepPhaseCycle_le_upper x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ
      hWU₁ hWU₂ hZU₁ hZU₂ e₁ e₂ f₁ f₂ p hp hne
  have hIS := hI.norm.mono'
    (measurable_dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ e₁ e₂ f₁ f₂).aestronglyMeasurable hDom
  have hB := integral_mono_ae hIS.norm hI.norm hDom
  exact ⟨hIS,hB,(norm_integral_le_integral_norm _).trans hB⟩

end
end AggarwalHuang
