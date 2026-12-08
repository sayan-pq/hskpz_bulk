import AggarwalHuang.DysonResidueReflectedCore

/-! # The full normalized reflected residue product on the actual small-phase core -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

def verticalGraphCutOffset (G : VerticalGraph) (c : ℝ) (z : ℂ) : ℂ :=
  verticalGraphCutValue G z-(if c < z.re then 1 else 0)

theorem norm_verticalGraphCutOffset_le_one (G : VerticalGraph) (c : ℝ) (z : ℂ) :
    ‖verticalGraphCutOffset G c z‖ ≤ 1 := by
  by_cases hG : (G.path z.im).re < z.re <;> by_cases hC : c < z.re <;>
    simp [verticalGraphCutOffset,verticalGraphCutValue,hG,hC]

theorem measurable_verticalGraphCutOffset (G : VerticalGraph) (c : ℝ) :
    Measurable (verticalGraphCutOffset G c) := by
  have hSet : MeasurableSet {z : ℂ | c < z.re} :=
    measurableSet_lt measurable_const Complex.continuous_re.measurable
  exact (measurable_verticalGraphCutValue G).sub (Measurable.ite hSet measurable_const measurable_const)

def dysonNormalizedFullResidueKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ((gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₁/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)*verticalGraphCutOffset GA cR z₁-
      verticalGraphCutOffset GA cR z₂)*
    (verticalGraphCutOffset GB cL z₁-
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)*verticalGraphCutOffset GB cL z₂)/
    (z₁-z₂)^2

theorem measurable_dysonNormalizedFullResidueKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL : ℝ) :
    Measurable (fun z : ℂ × ℂ => dysonNormalizedFullResidueKernel x GA GB t a b cR cL z.1 z.2) := by
  have hFa := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have hFb := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b).continuous.measurable
  have hA := measurable_verticalGraphCutOffset GA cR
  have hB := measurable_verticalGraphCutOffset GB cL
  have hLeft := (((hFa.comp measurable_fst).div (hFa.comp measurable_snd)).mul
    (hA.comp measurable_fst)).sub (hA.comp measurable_snd)
  have hRight := (hB.comp measurable_fst).sub
    (((hFb.comp measurable_snd).div (hFb.comp measurable_fst)).mul (hB.comp measurable_snd))
  have hDen := ((measurable_fst : Measurable (Prod.fst : ℂ × ℂ → ℂ)).sub measurable_snd).pow_const 2
  exact (hLeft.mul hRight).div hDen

theorem norm_dysonNormalizedFullResidueKernel_le {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ) {KA KB : ℝ}
    (hA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₁/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂‖ ≤ KA)
    (hB : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁‖ ≤ KB) :
    ‖dysonNormalizedFullResidueKernel x GA GB t a b cR cL z₁ z₂‖ ≤
      (KA+1)*(1+KB)/‖z₁-z₂‖^2 := by
  let A := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₁/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂
  let B := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₂/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁
  have hAN : 0 ≤ KA := (norm_nonneg A).trans hA
  have hAA : ‖A*verticalGraphCutOffset GA cR z₁-verticalGraphCutOffset GA cR z₂‖ ≤ KA+1 := by
    calc
      _ ≤ ‖A‖*‖verticalGraphCutOffset GA cR z₁‖+‖verticalGraphCutOffset GA cR z₂‖ := by
        simpa only [norm_mul] using norm_sub_le (A*verticalGraphCutOffset GA cR z₁) (verticalGraphCutOffset GA cR z₂)
      _ ≤ ‖A‖+1 := add_le_add
        (mul_le_of_le_one_right (norm_nonneg A) (norm_verticalGraphCutOffset_le_one GA cR z₁))
        (norm_verticalGraphCutOffset_le_one GA cR z₂)
      _ ≤ _ := add_le_add_left hA 1
  have hBB : ‖verticalGraphCutOffset GB cL z₁-B*verticalGraphCutOffset GB cL z₂‖ ≤ 1+KB := by
    calc
      _ ≤ ‖verticalGraphCutOffset GB cL z₁‖+‖B‖*‖verticalGraphCutOffset GB cL z₂‖ := by
        simpa only [norm_mul] using norm_sub_le (verticalGraphCutOffset GB cL z₁) (B*verticalGraphCutOffset GB cL z₂)
      _ ≤ 1+‖B‖ := add_le_add (norm_verticalGraphCutOffset_le_one GB cL z₁)
        (mul_le_of_le_one_right (norm_nonneg B) (norm_verticalGraphCutOffset_le_one GB cL z₂))
      _ ≤ _ := add_le_add_right hB 1
  dsimp only [dysonNormalizedFullResidueKernel]
  rw [norm_div,norm_mul,norm_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul hAA hBB (norm_nonneg _)
    (by linarith only [hAN] : 0 ≤ KA+1)) (sq_nonneg _)

set_option maxHeartbeats 1000000 in
theorem dysonCovarianceResidueOuterKernel_eq_normalizedFull {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL : ℝ) (z₁ z₂ : ℂ)
    (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ)) :
    dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z₁ z₂=
      (2*Real.pi*I:ℂ)^2*(t:ℂ)^2*dysonNormalizedFullResidueKernel x GA GB t a b cR cL z₁ z₂ := by
  have hFa := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t a z₂ hz₂
  have hFb := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t b z₁ hz₁
  by_cases h : z₁=z₂
  · simp only [h,dysonCovarianceResidueOuterKernel,gaussianTwoPoleResidueDifference,
      dysonNormalizedFullResidueKernel,sub_self,div_zero,mul_zero,pow_two]
  · have hD : z₁-z₂ ≠ 0 := sub_ne_zero.mpr h
    unfold dysonCovarianceResidueOuterKernel gaussianTwoPoleResidueDifference
      gaussianVerticalGraphPoleResidue dysonNormalizedFullResidueKernel verticalGraphCutOffset verticalGraphCutValue
    field_simp [hFa,hFb,hD]

set_option maxHeartbeats 1400000 in
theorem dyson_full_residue_reflected_core_integrable_integral_norm_le {m : ℕ}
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
    (GA GB : VerticalGraph) (EA EB cR cL : ℝ)
    (hAnchorA : EA=dysonGraphEdge t x u₁ v₁ ∨ EA=dysonGraphEdge t x u₂ v₂)
    (hAnchorB : EB=dysonGraphEdge t x u₁ v₁ ∨ EB=dysonGraphEdge t x u₂ v₂)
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
    let K := fun r : ℝ × ℝ => deriv S₁ r.1*conj (deriv S₂ r.2)*
      dysonNormalizedFullResidueKernel x GA GB t EA EB cR cL
        (S₁ r.1) (conj (S₂ r.2))
    IntegrableOn K R ((volume : Measure ℝ).prod volume) ∧
      (∫ r in R, ‖K r‖ ∂((volume : Measure ℝ).prod volume)) ≤ 256 := by
  intro R K
  have hR : MeasurableSet R := measurableSet_dysonRadialPhaseCoreRegion x u₁ v₁ u₂ v₂ P
  have hPaths : Measurable (fun r : ℝ × ℝ => (S₁ r.1,conj (S₂ r.2))) :=
    (hDiff₁.continuous.measurable.comp measurable_fst).prodMk
      (Complex.continuous_conj.measurable.comp (hDiff₂.continuous.measurable.comp measurable_snd))
  have hVel : Measurable (fun r : ℝ × ℝ => deriv S₁ r.1*conj (deriv S₂ r.2)) :=
    (hDeriv₁.measurable.comp measurable_fst).mul
      (Complex.continuous_conj.measurable.comp (hDeriv₂.measurable.comp measurable_snd))
  have hBase : Measurable (fun z : ℂ × ℂ => dysonNormalizedFullResidueKernel x GA GB t EA EB cR cL z.1 z.2) :=
    measurable_dysonNormalizedFullResidueKernel x GA GB t EA EB cR cL
  have hPathKernel : Measurable (fun r : ℝ × ℝ => dysonNormalizedFullResidueKernel x GA GB t EA EB cR cL
      (S₁ r.1) (conj (S₂ r.2))) := by
    change Measurable ((fun z : ℂ × ℂ => dysonNormalizedFullResidueKernel x GA GB t EA EB cR cL z.1 z.2) ∘
      (fun r : ℝ × ℝ => (S₁ r.1,conj (S₂ r.2))))
    exact hBase.comp hPaths
  have hK : Measurable K := by
    change Measurable (fun r : ℝ × ℝ => (deriv S₁ r.1*conj (deriv S₂ r.2))*
      dysonNormalizedFullResidueKernel x GA GB t EA EB cR cL (S₁ r.1) (conj (S₂ r.2)))
    exact hVel.mul hPathKernel
  have hPoint (r : ℝ × ℝ) (hr : r ∈ R) :
      |r.1| ≤ v₁ ∧ |r.2| ≤ v₂ ∧ ‖K r‖ ≤ 64/(v₁*v₂) := by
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
    have hGauge (E : ℝ) (hAnchor : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) :
        ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S₁ r.1)/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S₂ r.2)‖ ≤ 3 ∧
        ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S₂ r.2)/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S₁ r.1)‖ ≤ 3 := by
      rcases hAnchor with h|h
      · rw [h]
        have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
          rw [abs_sub_comm];exact hShift
        have hG := dyson_small_phase_mixed_gauge_bound (q₁:=q₂) (q₂:=q₁)
          (z₁:=S₂ r.2) (z₂:=S₁ r.1) x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl k₂ hBand₂
          hP hN hT hInv hb ha hShift' hq₂ hr.2 hq₁ hr.1
          (hUpper₂ r.2) (hUpper₁ r.1) (hPhase₂ r.2) (hPhase₁ r.1)
        exact ⟨hG.2,hG.1⟩
      · rw [h]
        exact dyson_small_phase_mixed_gauge_bound (q₁:=q₁) (q₂:=q₂)
          (z₁:=S₁ r.1) (z₂:=S₂ r.2) x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ hBand₁
          hP hN hT hInv ha hb hShift hq₁ hr.1 hq₂ hr.2
          (hUpper₁ r.1) (hUpper₂ r.2) (hPhase₁ r.1) (hPhase₂ r.2)
    have hGaugeStarA : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t EA (S₁ r.1)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t EA (conj (S₂ r.2))‖ ≤ 3 := by
      rw [gaussianInverseHeatIntegrand_dyson_conj,norm_div,norm_conj]
      simpa only [norm_div] using (hGauge EA hAnchorA).1
    have hGaugeStarB : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t EB (conj (S₂ r.2))/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t EB (S₁ r.1)‖ ≤ 3 := by
      rw [gaussianInverseHeatIntegrand_dyson_conj,norm_div,norm_conj]
      simpa only [norm_div] using (hGauge EB hAnchorB).2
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
    have hPole := norm_dysonNormalizedFullResidueKernel_le x GA GB t EA EB cR cL
      (S₁ r.1) (conj (S₂ r.2)) hGaugeStarA hGaugeStarB
    norm_num only [show ((3:ℝ)+1)*(1+3)=16 by norm_num] at hPole
    have hPole' : ‖dysonNormalizedFullResidueKernel x GA GB t EA EB cR cL
        (S₁ r.1) (conj (S₂ r.2))‖ ≤ 16/(v₁*v₂) :=
      hPole.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos hv₁ hv₂) hSquare)
    have hVelProduct : ‖deriv S₁ r.1‖*‖deriv S₂ r.2‖ ≤ 4 := by
      have h := mul_le_mul hVel₁ hVel₂ (norm_nonneg (deriv S₂ r.2)) (by norm_num : (0:ℝ) ≤ 2)
      norm_num at h ⊢
      exact h
    refine ⟨hParam₁,hParam₂,?_⟩
    change ‖deriv S₁ r.1*conj (deriv S₂ r.2)*
      dysonNormalizedFullResidueKernel x GA GB t EA EB cR cL
        (S₁ r.1) (conj (S₂ r.2))‖ ≤ 64/(v₁*v₂)
    rw [norm_mul,norm_mul,norm_conj]
    have h := mul_le_mul hVelProduct hPole'
      (norm_nonneg (dysonNormalizedFullResidueKernel x GA GB t EA EB cR cL
        (S₁ r.1) (conj (S₂ r.2)))) (by norm_num : (0:ℝ) ≤ 4)
    exact h.trans_eq (by ring)
  have hSub : R ⊆ Icc (-v₁) v₁ ×ˢ Icc (-v₂) v₂ := fun r hr =>
    ⟨abs_le.mp (hPoint r hr).1,abs_le.mp (hPoint r hr).2.1⟩
  simpa only [show (4:ℝ)*64=256 by norm_num] using
    twoCoordinate_rectangle_integrable_integral_norm_le hR hv₁ hv₂ (by norm_num : (0:ℝ) ≤ 64)
      hSub hK.aestronglyMeasurable (fun r hr => (hPoint r hr).2.2)

end
end AggarwalHuang
