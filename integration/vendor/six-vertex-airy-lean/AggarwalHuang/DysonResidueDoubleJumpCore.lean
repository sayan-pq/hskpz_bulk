import AggarwalHuang.DysonResidueJumpDecomposition
import AggarwalHuang.DysonDoubleGraphCutJump
import AggarwalHuang.DysonRadialMorseCoordinateNorm
import AggarwalHuang.DysonSmallPhaseGaugeBound
import AggarwalHuang.TwoCoordinatePoleSourceLogIntegral
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds
import AggarwalHuang.DysonSmallPhaseRadialVelocity

/-!
# The actual pure double-jump residue core is logarithmically integrable

The support geometry, polynomial lower cutoff and Gaussian gauge bound
are all derived from actual source and phase data. The genuine radial
velocity bound, including the saddle, is derived internally from the
actual quadratic phase law.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

def dysonDoubleJumpCoreRegion {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (S₁ S₂ : ℝ → ℂ) (u₁ v₁ u₂ v₂ P : ℝ) : Set (ℝ × ℝ) :=
  {r | ‖dysonSaddleHessian x u₁ v₁‖*r.1^2/2 ≤ (P^2)⁻¹ ∧
    ‖dysonSaddleHessian x u₂ v₂‖*r.2^2/2 ≤ (P^2)⁻¹} ∩
  {r | verticalGraphCutValue GA (S₁ r.1)-verticalGraphCutValue GA (S₂ r.2) ≠ 0 ∧
    verticalGraphCutValue GB (S₁ r.1)-verticalGraphCutValue GB (S₂ r.2) ≠ 0}

theorem measurableSet_dysonDoubleJumpCoreRegion {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (S₁ S₂ : ℝ → ℂ) (hS₁ : Measurable S₁) (hS₂ : Measurable S₂)
    (u₁ v₁ u₂ v₂ P : ℝ) :
    MeasurableSet (dysonDoubleJumpCoreRegion x GA GB S₁ S₂ u₁ v₁ u₂ v₂ P) := by
  have hA := measurable_verticalGraphCutValue GA
  have hB := measurable_verticalGraphCutValue GB
  have hQ₁ : Measurable (fun r : ℝ × ℝ => ‖dysonSaddleHessian x u₁ v₁‖*r.1^2/2) := by fun_prop
  have hQ₂ : Measurable (fun r : ℝ × ℝ => ‖dysonSaddleHessian x u₂ v₂‖*r.2^2/2) := by fun_prop
  have hJ₁ := ((hA.comp (hS₁.comp measurable_fst)).sub (hA.comp (hS₂.comp measurable_snd)))
  have hJ₂ := ((hB.comp (hS₁.comp measurable_fst)).sub (hB.comp (hS₂.comp measurable_snd)))
  exact ((measurableSet_le hQ₁ measurable_const).inter
    (measurableSet_le hQ₂ measurable_const)).inter
      ((measurableSet_eq_fun hJ₁ measurable_const).compl.inter (measurableSet_eq_fun hJ₂ measurable_const).compl)

theorem dyson_residue_doubleJump_core_integrable_log {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P E : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (hAnchor : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂)
    (GA GB : VerticalGraph)
    (hGA : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (GA.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (hGB : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (GB.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hDeriv₁ : Continuous (deriv S₁)) (hDeriv₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    :
    let R := dysonDoubleJumpCoreRegion x GA GB S₁ S₂ u₁ v₁ u₂ v₂ P
    let K := fun r : ℝ × ℝ => deriv S₁ r.1*deriv S₂ r.2*
      dysonNormalizedResidueDoubleJumpKernel x GA GB t E (S₁ r.1) (S₂ r.2)
    IntegrableOn K R ((volume : Measure ℝ).prod volume) ∧
      (∫ r in R,‖K r‖ ∂((volume : Measure ℝ).prod volume)) ≤ 202752*Real.log P := by
  intro R K
  let D : ℝ × ℝ → ℝ := fun r => ‖S₁ r.1-S₂ r.2‖
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hR : MeasurableSet R := measurableSet_dysonDoubleJumpCoreRegion x GA GB S₁ S₂
    hDiff₁.continuous.measurable hDiff₂.continuous.measurable u₁ v₁ u₂ v₂ P
  have hZ₁ : Measurable (fun r : ℝ × ℝ => S₁ r.1) :=
    hDiff₁.continuous.measurable.comp measurable_fst
  have hZ₂ : Measurable (fun r : ℝ × ℝ => S₂ r.2) :=
    hDiff₂.continuous.measurable.comp measurable_snd
  have hD : Measurable D := (hZ₁.sub hZ₂).norm
  have hV₁ : Measurable (fun r : ℝ × ℝ => deriv S₁ r.1) := hDeriv₁.measurable.comp measurable_fst
  have hV₂ : Measurable (fun r : ℝ × ℝ => deriv S₂ r.2) := hDeriv₂.measurable.comp measurable_snd
  have hZPair : Measurable (fun r : ℝ × ℝ => (S₁ r.1,S₂ r.2)) := hZ₁.prodMk hZ₂
  have hBase : Measurable (fun z : ℂ × ℂ =>
      dysonNormalizedResidueDoubleJumpKernel x GA GB t E z.1 z.2) :=
    measurable_dysonNormalizedResidueDoubleJumpKernel x GA GB t E
  have hRaw : Measurable (fun r : ℝ × ℝ =>
      dysonNormalizedResidueDoubleJumpKernel x GA GB t E (S₁ r.1) (S₂ r.2)) := by
    change Measurable ((fun z : ℂ × ℂ =>
      dysonNormalizedResidueDoubleJumpKernel x GA GB t E z.1 z.2) ∘
        (fun r : ℝ × ℝ => (S₁ r.1,S₂ r.2)))
    exact hBase.comp hZPair
  have hK : Measurable K := (hV₁.mul hV₂).mul hRaw
  have hData (r : ℝ × ℝ) (hr : r ∈ R) :
      (140000*P^10)⁻¹ ≤ D r ∧ D r ≤ P^2 ∧
      |r.1| ≤ 4*D r ∧ |r.2| ≤ 4*D r ∧ ‖K r‖ ≤ 12/(D r)^2 := by
    have hCore₁ := hr.1.1
    have hCore₂ := hr.1.2
    have hJump₁ := (verticalGraphCutValue_sub_ne_zero_iff GA (S₁ r.1) (S₂ r.2)).mp hr.2.1
    have hJump₂ := (verticalGraphCutValue_sub_ne_zero_iff GB (S₁ r.1) (S₂ r.2)).mp hr.2.2
    have hq₁ : 0 ≤ ‖dysonSaddleHessian x u₁ v₁‖*r.1^2/2 := by positivity
    have hq₂ : 0 ≤ ‖dysonSaddleHessian x u₂ v₂‖*r.2^2/2 := by positivity
    obtain ⟨hOne,hTwo,-,hObs⟩ := dyson_small_phase_double_graph_cut_jump_localizes x ht hv₁ hv₂ hMass₁ hMass₂
      GA GB hGA hGB (hUpper₁ r.1) (hUpper₂ r.2) k₁ k₂ hBand₁ hBand₂ hP hq₁ hCore₁ hq₂ hCore₂
      (hPhase₁ r.1) (hPhase₂ r.2) hJump₁ hJump₂
    obtain ⟨hC₁,hSmall₁⟩ := norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv₁ hMass₁ k₁ hBand₁ hP
      S₁ hUpper₁ hPhase₁ hCore₁
    obtain ⟨hC₂,hSmall₂⟩ := norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv₂ hMass₂ k₂ hBand₂ hP
      S₂ hUpper₂ hPhase₂ hCore₂
    have hLower : (140000*P^10)⁻¹ ≤ D r := by
      rw [hShift] at hObs
      have he : (10000*P^10)⁻¹/14=(140000*P^10)⁻¹ := by field_simp;ring
      rw [←he]
      change (10000*P^10)⁻¹/14 ≤ ‖S₁ r.1-S₂ r.2‖
      linarith only [hObs]
    have hBall₁ : S₁ r.1 ∈ Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := by
      apply Metric.mem_ball.mpr;rw [dist_eq_norm];linarith only [hSmall₁,hv₁]
    have hBall₂ : S₂ r.2 ∈ Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400) := by
      apply Metric.mem_ball.mpr;rw [dist_eq_norm];linarith only [hSmall₂,hv₂]
    have hNorm₁ := (dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ rfl k₁
      (hBand₁.trans (by norm_num)) hP1 hN hT hInv ha hBall₁).1
    have hNorm₂ := (dyson_band_morse_source_point_commonCap_bounds x ht hv₂ hMass₂ rfl k₂
      (hBand₂.trans (by norm_num)) hP1 hN hT hInv hb hBall₂).1
    have hUpper : D r ≤ P^2 := by
      have hN := (norm_sub_le (S₁ r.1) (S₂ r.2)).trans (add_le_add hNorm₁ hNorm₂)
      change ‖S₁ r.1-S₂ r.2‖ ≤ P^2
      nlinarith only [hN,hP,mul_nonneg hP0.le (show 0 ≤ P-6 by linarith)]
    have hCoord₁ := norm_dysonMorseCoordinate_le_four_gap x ht hv₁ hMass₁ hSmall₁ hOne (norm_nonneg _)
    have hCoord₂ := norm_dysonMorseCoordinate_le_four_gap x ht hv₂ hMass₂ hSmall₂ hTwo (norm_nonneg _)
    rw [hC₁] at hCoord₁
    rw [hC₂] at hCoord₂
    have hRatio : ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S₂ r.2)/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S₁ r.1)‖ ≤ 3 := by
      rcases hAnchor with rfl|rfl
      · exact (dyson_small_phase_mixed_gauge_bound x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl k₂ hBand₂
          hP hN hT hInv hb ha (by simpa only [abs_sub_comm] using hShift.le)
          hq₂ hCore₂ hq₁ hCore₁ (hUpper₂ r.2) (hUpper₁ r.1) (hPhase₂ r.2) (hPhase₁ r.1)).1
      · exact (dyson_small_phase_mixed_gauge_bound x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁ hBand₁
          hP hN hT hInv ha hb hShift.le hq₁ hCore₁ hq₂ hCore₂ (hUpper₁ r.1) (hUpper₂ r.2)
          (hPhase₁ r.1) (hPhase₂ r.2)).2
    have hKernel := norm_dysonNormalizedResidueDoubleJumpKernel_le x GA GB t E (S₁ r.1) (S₂ r.2) hRatio
    have hVel := mul_le_mul (norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP S₁ hDiff₁ hDeriv₁ hUpper₁ hPhase₁ hCore₁) (norm_deriv_dyson_small_radial_ascent_le_two x ht hv₂ hMass₂ k₂ hBand₂ hP S₂ hDiff₂ hDeriv₂ hUpper₂ hPhase₂ hCore₂)
      (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    have hDom : ‖K r‖ ≤ 12/(D r)^2 := by
      dsimp only [K,D]
      rw [norm_mul,norm_mul]
      have h := mul_le_mul hVel hKernel (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2*2)
      exact h.trans_eq (by ring)
    exact ⟨hLower,hUpper,hCoord₁,hCoord₂,hDom⟩
  have hDelta : 0 < (140000*P^10)⁻¹ := by positivity
  have hDeltaR : (140000*P^10)⁻¹ ≤ P^2 := by
    have hOne : (140000*P^10)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [(one_le_pow₀ hP1 : (1:ℝ) ≤ P^10)])
    exact hOne.trans (one_le_pow₀ hP1)
  have hBound := twoCoordinatePole_integrable_integral_norm_le_source_log hR D hD
    (by norm_num : (0:ℝ) ≤ 12) (by norm_num : (0:ℝ) ≤ 4) hDelta hDeltaR
    (by linarith : (2:ℝ) ≤ P) (le_refl _) (le_refl _) hK.aestronglyMeasurable
    (fun r hr => ⟨(hData r hr).1,(hData r hr).2.1⟩)
    (fun r hr => ⟨(hData r hr).2.2.1,(hData r hr).2.2.2.1⟩)
    (fun r hr => (hData r hr).2.2.2.2)
  exact ⟨hBound.1,by norm_num only at hBound ⊢;exact hBound.2⟩

end
end AggarwalHuang
