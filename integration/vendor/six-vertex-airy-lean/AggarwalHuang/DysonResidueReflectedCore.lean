import AggarwalHuang.DysonResidueJumpDecomposition
import AggarwalHuang.DysonDoubleGraphCutJump
import AggarwalHuang.DysonSmallPhaseRadialVelocity
import AggarwalHuang.DysonSmallPhaseGaugeBound
import AggarwalHuang.TwoCoordinateRectangleIntegral

/-! # The reflected residue double-jump kernel on the full small-phase core -/

namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

def dysonRadialPhaseCoreRegion {n : ℕ} (x : Fin n → ℝ)
    (u₁ v₁ u₂ v₂ P : ℝ) : Set (ℝ×ℝ) :=
  {r | ‖dysonSaddleHessian x u₁ v₁‖*r.1^2/2 ≤ (P^2)⁻¹ ∧
    ‖dysonSaddleHessian x u₂ v₂‖*r.2^2/2 ≤ (P^2)⁻¹}

theorem measurableSet_dysonRadialPhaseCoreRegion {n : ℕ} (x : Fin n → ℝ)
    (u₁ v₁ u₂ v₂ P : ℝ) : MeasurableSet (dysonRadialPhaseCoreRegion x u₁ v₁ u₂ v₂ P) := by
  have hQ₁ : Measurable (fun r : ℝ×ℝ => ‖dysonSaddleHessian x u₁ v₁‖*r.1^2/2) := by fun_prop
  have hQ₂ : Measurable (fun r : ℝ×ℝ => ‖dysonSaddleHessian x u₂ v₂‖*r.2^2/2) := by fun_prop
  exact (measurableSet_le hQ₁ measurable_const).inter (measurableSet_le hQ₂ measurable_const)

theorem norm_morseCoordinate_le_height_of_small_displacement
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {z : ℂ} (hSmall : ‖z-stieltjesSpectralPoint u v‖ ≤ v/12800) :
    ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ v ∧ v/2 ≤ z.im := by
  have h := norm_dysonMorseCoordinate_le_four_gap x ht hv hMass hSmall
    (show ‖z-stieltjesSpectralPoint u v‖ ≤ 3*(v/4) by linarith only [hSmall,hv])
    (show 0 ≤ v/4 by positivity)
  have hIm := Complex.abs_im_le_norm (z-stieltjesSpectralPoint u v)
  simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hIm
  exact ⟨by linarith only [h],by linarith only [(abs_le.mp hIm).1,hSmall,hv]⟩

theorem dyson_residue_reflected_full_core_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (GA GB : VerticalGraph) (E : ℝ)
    (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂)
    (S₁ S₂ : ℝ → ℂ)
    (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hDeriv₁ : Continuous (deriv S₁)) (hDeriv₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) :
    let R := dysonRadialPhaseCoreRegion x u₁ v₁ u₂ v₂ P
    let K := fun r : ℝ×ℝ => deriv S₁ r.1*conj (deriv S₂ r.2)*
      dysonNormalizedResidueDoubleJumpKernel x GA GB t E
        (S₁ r.1) (conj (S₂ r.2))
    IntegrableOn K R ((volume : Measure ℝ).prod volume) ∧
      (∫ r in R, ‖K r‖ ∂((volume : Measure ℝ).prod volume)) ≤ 48 := by
  intro R K
  have hR : MeasurableSet R := measurableSet_dysonRadialPhaseCoreRegion x u₁ v₁ u₂ v₂ P
  have hPaths : Measurable (fun r : ℝ×ℝ => (S₁ r.1,conj (S₂ r.2))) :=
    (hDiff₁.continuous.measurable.comp measurable_fst).prodMk
      (Complex.continuous_conj.measurable.comp (hDiff₂.continuous.measurable.comp measurable_snd))
  have hVel : Measurable (fun r : ℝ×ℝ => deriv S₁ r.1*conj (deriv S₂ r.2)) :=
    (hDeriv₁.measurable.comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp (hDeriv₂.measurable.comp measurable_snd))
  have hBase : Measurable (fun z : ℂ × ℂ => dysonNormalizedResidueDoubleJumpKernel x GA GB t E z.1 z.2) :=
    measurable_dysonNormalizedResidueDoubleJumpKernel x GA GB t E
  have hPathKernel : Measurable (fun r : ℝ×ℝ => dysonNormalizedResidueDoubleJumpKernel x GA GB t E
      (S₁ r.1) (conj (S₂ r.2))) := by
    change Measurable ((fun z : ℂ × ℂ => dysonNormalizedResidueDoubleJumpKernel x GA GB t E z.1 z.2) ∘
      (fun r : ℝ×ℝ => (S₁ r.1,conj (S₂ r.2))))
    exact hBase.comp hPaths
  have hK : Measurable K := by
    change Measurable (fun r : ℝ×ℝ => (deriv S₁ r.1*conj (deriv S₂ r.2))*
      dysonNormalizedResidueDoubleJumpKernel x GA GB t E (S₁ r.1) (conj (S₂ r.2)))
    exact hVel.mul hPathKernel
  have hPoint (r : ℝ×ℝ) (hr : r ∈ R) :
      |r.1| ≤ v₁ ∧ |r.2| ≤ v₂ ∧ ‖K r‖ ≤ 12/(v₁*v₂) := by
    obtain ⟨hC₁,hSmall₁⟩ := norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv₁ hMass₁ k₁ hBand₁
      hP S₁ hUpper₁ hPhase₁ hr.1
    obtain ⟨hC₂,hSmall₂⟩ := norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv₂ hMass₂ k₂ hBand₂
      hP S₂ hUpper₂ hPhase₂ hr.2
    obtain ⟨hParam₁,hIm₁⟩ := norm_morseCoordinate_le_height_of_small_displacement x ht hv₁ hMass₁ hSmall₁
    obtain ⟨hParam₂,hIm₂⟩ := norm_morseCoordinate_le_height_of_small_displacement x ht hv₂ hMass₂ hSmall₂
    rw [hC₁] at hParam₁
    rw [hC₂] at hParam₂
    have hVel₁ := norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP
      S₁ hDiff₁ hDeriv₁ hUpper₁ hPhase₁ hr.1
    have hVel₂ := norm_deriv_dyson_small_radial_ascent_le_two x ht hv₂ hMass₂ k₂ hBand₂ hP
      S₂ hDiff₂ hDeriv₂ hUpper₂ hPhase₂ hr.2
    let q₁ := ‖dysonSaddleHessian x u₁ v₁‖*r.1^2/2
    let q₂ := ‖dysonSaddleHessian x u₂ v₂‖*r.2^2/2
    have hq₁ : 0 ≤ q₁ := by dsimp only [q₁];positivity
    have hq₂ : 0 ≤ q₂ := by dsimp only [q₂];positivity
    have hGauge : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S₂ r.2)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S₁ r.1)‖ ≤ 3 := by
      rcases hE with h|h
      · rw [h]
        have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
          rw [abs_sub_comm];exact hShift
        exact (dyson_small_phase_mixed_gauge_bound (q₁:=q₂) (q₂:=q₁)
          (z₁:=S₂ r.2) (z₂:=S₁ r.1) x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl k₂ hBand₂
          hP hN hT hInv hb ha hShift' hq₂ hr.2 hq₁ hr.1
          (hUpper₂ r.2) (hUpper₁ r.1) (hPhase₂ r.2) (hPhase₁ r.1)).1
      · rw [h]
        exact (dyson_small_phase_mixed_gauge_bound (q₁:=q₁) (q₂:=q₂)
          (z₁:=S₁ r.1) (z₂:=S₂ r.2) x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ hBand₁
          hP hN hT hInv ha hb hShift hq₁ hr.1 hq₂ hr.2
          (hUpper₁ r.1) (hUpper₂ r.2) (hPhase₁ r.1) (hPhase₂ r.2)).2
    have hGaugeStar : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (conj (S₂ r.2))/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S₁ r.1)‖ ≤ 3 := by
      rw [gaussianInverseHeatIntegrand_dyson_conj,norm_div,norm_conj]
      simpa only [norm_div] using hGauge
    let d := ‖S₁ r.1-conj (S₂ r.2)‖
    have hDistance : (v₁+v₂)/2 ≤ d := by
      have h := Complex.im_le_norm (S₁ r.1-conj (S₂ r.2))
      rw [Complex.sub_im,Complex.conj_im,sub_neg_eq_add] at h
      change (v₁+v₂)/2 ≤ ‖S₁ r.1-conj (S₂ r.2)‖
      linarith only [h,hIm₁,hIm₂]
    have hD : 0 < d := lt_of_lt_of_le (by positivity : 0 < (v₁+v₂)/2) hDistance
    have hSquare : v₁*v₂ ≤ d^2 := by
      have h := mul_self_le_mul_self (by positivity : 0 ≤ (v₁+v₂)/2) hDistance
      nlinarith only [h,sq_nonneg (v₁-v₂)]
    have hPole := norm_dysonNormalizedResidueDoubleJumpKernel_le x GA GB t
      E (S₁ r.1) (conj (S₂ r.2)) hGaugeStar
    have hPole' : ‖dysonNormalizedResidueDoubleJumpKernel x GA GB t E
        (S₁ r.1) (conj (S₂ r.2))‖ ≤ 3/(v₁*v₂) :=
      hPole.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos hv₁ hv₂) hSquare)
    have hVelProduct : ‖deriv S₁ r.1‖*‖deriv S₂ r.2‖ ≤ 4 := by
      have h := mul_le_mul hVel₁ hVel₂ (norm_nonneg (deriv S₂ r.2)) (by norm_num : (0:ℝ) ≤ 2)
      norm_num at h ⊢
      exact h
    refine ⟨hParam₁,hParam₂,?_⟩
    change ‖deriv S₁ r.1*conj (deriv S₂ r.2)*
      dysonNormalizedResidueDoubleJumpKernel x GA GB t E
        (S₁ r.1) (conj (S₂ r.2))‖ ≤ 12/(v₁*v₂)
    rw [norm_mul,norm_mul,norm_conj]
    have h := mul_le_mul hVelProduct hPole'
      (norm_nonneg (dysonNormalizedResidueDoubleJumpKernel x GA GB t E
        (S₁ r.1) (conj (S₂ r.2)))) (by norm_num : (0:ℝ) ≤ 4)
    exact h.trans_eq (by ring)
  have hSub : R ⊆ Icc (-v₁) v₁ ×ˢ Icc (-v₂) v₂ := fun r hr =>
    ⟨abs_le.mp (hPoint r hr).1,abs_le.mp (hPoint r hr).2.1⟩
  simpa only [show (4:ℝ)*12=48 by norm_num] using
    twoCoordinate_rectangle_integrable_integral_norm_le hR hv₁ hv₂ (by norm_num : (0:ℝ) ≤ 12)
      hSub hK.aestronglyMeasurable (fun r hr => (hPoint r hr).2.2)

end
end AggarwalHuang
