import AggarwalHuang.DysonPhaseCycleSeparatedCells
import AggarwalHuang.DysonPhaseCycleObservationSymmetry

/-! # Actual phase cycles with ascending coordinates in the local core -/
namespace AggarwalHuang
open Set Complex Filter MeasureTheory
open scoped Topology
noncomputable section

section
variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
  (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
  (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
  (k₁ k₂ : ℕ)
  (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
    Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
  (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
    Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
  (hP : 100000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
  (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
  (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
  (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
  (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
  (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
  (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
  (hW₁ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W₁ q)=
    finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
  (hW₂ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W₂ q)=
    finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
  (hZ₁ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ q)=
    finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
  (hZ₂ : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₂ q)=
    finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
  (hZE₁ : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
  (hZE₂ : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
  (hWE₁ : Tendsto W₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
  (hWE₂ : Tendsto W₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))

section FirstAscendingLocal
variable (G₁ : OpenPartialHomeomorph ℂ ℂ) {d₁ : ℂ} {r₁ κ₁ : ℝ}
  (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
  (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
  (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
  (hdL₁ : (6/7:ℝ) ≤ ‖d₁‖) (hdU₁ : ‖d₁‖ ≤ 8/7)
  (hr₁ : 0 < r₁) (hκ₁ : 0 < κ₁)
  (hD₁ : dysonSaddleHessian x u₁ v₁*d₁^2=((κ₁:ℝ):ℂ))
  (hScale₁ : κ₁*r₁^2/2=(P^2)⁻¹) (hSmall₁ : 10*r₁ ≤ v₁/6400)

include ht hv₁ hv₂ hMass₁ hMass₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
 hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂ hWE₁ hWE₂
 hG₁ hSrc₁ hTarget₁ hdL₁ hdU₁ hr₁ hκ₁ hD₁ hScale₁ hSmall₁
include hZE₁

theorem dyson_phase_cycle_one_ascending_local_integrable_integral_le_log_eight :
    let F := dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := dysonLocalPhaseMeasure P
    let ν := dysonFarPhaseMeasure P
    Integrable F ((ν.prod ν).prod (ν.prod μ)) ∧
      (∫ p,‖F p‖ ∂(ν.prod ν).prod (ν.prod μ)) ≤ 10000000000000000000000000000*(Real.log P)^8 := by
  intro F μ ν
  have hP0 : 0 < P := by linarith only [hP]
  have hZero₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero];positivity
  have hZero₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero];positivity
  have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  have hRaw₁₂ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₁ hv₁ hMass₁ hMass₁
    k₁ k₁ hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hZero₁ G₁ hG₁ hSrc₁ hTarget₁ d₁ hdL₁ hdU₁
    hr₁ hκ₁ (Or.inl rfl) (by simpa only [one_mul] using hD₁) hScale₁ hSmall₁
    Z₂ W₁ hZU₂ hWU₁
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₂ q)
    (by intro q;simpa only [one_mul] using hW₁ q) hWE₁
  have hNorm₁₂ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁) Z₂ W₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁)) (μ.prod ν) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁) Z₂ W₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁) p ∂μ.prod ν) ≤ 100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hRaw₁₂
  have hPair₁₂ := dysonSteepPhaseWeightedPair_reverse_bound x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁)
    Z₂ W₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁) μ ν hNorm₁₂
  have hRaw₂₂ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G₁ hG₁ hSrc₁ hTarget₁ d₁ hdL₁ hdU₁
    hr₁ hκ₁ (Or.inl rfl) (by simpa only [one_mul] using hD₁) hScale₁ hSmall₁
    Z₂ W₂ hZU₂ hWU₂
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₂ q)
    (by intro q;simpa only [one_mul] using hW₂ q) hWE₂
  have hNorm₂₂ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) Z₂ W₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)) (μ.prod ν) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) Z₂ W₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p ∂μ.prod ν) ≤ 100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hRaw₂₂
  have hPair₂₂ := dysonSteepPhaseWeightedPair_reverse_bound x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
    Z₂ W₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) μ ν hNorm₂₂
  have hFF₁₁ := dyson_mixed_steep_pole_pair_cutoff_integral_le_log_four x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ (by linarith only [hP]) hN hT hInv hA hAP hX ha hb hShift
    W₁ Z₁ hWU₁ hZU₁ hW₁ hZ₁ hWE₁ hZE₁
  have hLarge₁₁ := integrable_pair_larger_cutoff_and_integral_le
    (show (P^2)⁻¹ ≤ 100*(P^2)⁻¹ by
      have hNonneg : 0 ≤ (P^2)⁻¹ := by positivity
      linarith only [hNonneg])
    (dysonSteepPhaseWeightedPair_nonneg x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ Z₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)) hFF₁₁.1
  have hPair₁₁ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ Z₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)) (ν.prod ν) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ Z₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p ∂ν.prod ν) ≤ 100000000000000*(Real.log P)^4 := by
    refine ⟨?_,?_⟩
    · simpa only [ν,dysonFarPhaseMeasure,Measure.prod_restrict] using hLarge₁₁.1
    · have hB := hLarge₁₁.2.trans hFF₁₁.2
      change (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ Z₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p ∂ν.prod ν) ≤ _ at hB
      exact hB.trans (by gcongr;norm_num)
  have hFF₂₁ := dyson_mixed_steep_pole_pair_cutoff_integral_le_log_four x ht hv₂ hv₂ hMass₂ hMass₂
    k₂ k₂ hBand₂ hBand₂ (by linarith only [hP]) hN hT hInv hA hAP hX hb hb hZero₂
    W₂ Z₁ hWU₂ hZU₁ hW₂ hZ₁ hWE₂ hZE₁
  have hLarge₂₁ := integrable_pair_larger_cutoff_and_integral_le
    (show (P^2)⁻¹ ≤ 100*(P^2)⁻¹ by
      have hNonneg : 0 ≤ (P^2)⁻¹ := by positivity
      linarith only [hNonneg])
    (dysonSteepPhaseWeightedPair_nonneg x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) W₂ Z₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂)) hFF₂₁.1
  have hPair₂₁ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) W₂ Z₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂)) (ν.prod ν) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) W₂ Z₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) p ∂ν.prod ν) ≤ 100000000000000*(Real.log P)^4 := by
    refine ⟨?_,?_⟩
    · simpa only [ν,dysonFarPhaseMeasure,Measure.prod_restrict] using hLarge₂₁.1
    · have hB := hLarge₂₁.2.trans hFF₂₁.2
      change (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) W₂ Z₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) p ∂ν.prod ν) ≤ _ at hB
      exact hB.trans (by gcongr;norm_num)
  obtain ⟨hI,hB⟩ := dysonSteepPhaseCycle_integrable_integral_le_square_product_pair_bound x t
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ W₂ Z₁ Z₂
    (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) hW₁ hW₂ hZ₁ hZ₂
    ν ν ν μ (ae_pos_dysonFarPhaseMeasure hP0) (ae_pos_dysonFarPhaseMeasure hP0)
    (ae_pos_dysonFarPhaseMeasure hP0) (ae_pos_dysonLocalPhaseMeasure P) (by positivity)
    hPair₁₁.1 hPair₂₂.1 hPair₁₂.1 hPair₂₁.1 hPair₁₁.2 hPair₂₂.2 hPair₁₂.2 hPair₂₁.2
  exact ⟨hI,hB.trans_eq (by ring)⟩

omit hZE₁

section SecondAscendingLocal
variable (G₂ : OpenPartialHomeomorph ℂ ℂ) {d₂ : ℂ} {r₂ κ₂ : ℝ}
  (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
  (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
  (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
  (hdL₂ : (6/7:ℝ) ≤ ‖d₂‖) (hdU₂ : ‖d₂‖ ≤ 8/7)
  (hr₂ : 0 < r₂) (hκ₂ : 0 < κ₂)
  (hD₂ : dysonSaddleHessian x u₂ v₂*d₂^2=((κ₂:ℝ):ℂ))
  (hScale₂ : κ₂*r₂^2/2=(P^2)⁻¹) (hSmall₂ : 10*r₂ ≤ v₂/6400)

include hG₂ hSrc₂ hTarget₂ hdL₂ hdU₂ hr₂ hκ₂ hD₂ hScale₂ hSmall₂

theorem dyson_phase_cycle_two_ascending_local_integrable_integral_le_log_eight :
    let F := dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := dysonLocalPhaseMeasure P
    let ν := dysonFarPhaseMeasure P
    Integrable F ((ν.prod μ).prod (ν.prod μ)) ∧
      (∫ p,‖F p‖ ∂(ν.prod μ).prod (ν.prod μ)) ≤ 10000000000000000000000000000*(Real.log P)^8 := by
  intro F μ ν
  have hP0 : 0 < P := by linarith only [hP]
  have hZero₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero];positivity
  have hZero₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero];positivity
  have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  have hRaw₁₁ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hShift' G₂ hG₂ hSrc₂ hTarget₂ d₂ hdL₂ hdU₂
    hr₂ hκ₂ (Or.inl rfl) (by simpa only [one_mul] using hD₂) hScale₂ hSmall₂
    Z₁ W₁ hZU₁ hWU₁
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₁ q)
    (by intro q;simpa only [one_mul] using hW₁ q) hWE₁
  have hNorm₁₁ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) Z₁ W₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)) (μ.prod ν) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) Z₁ W₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁) p ∂μ.prod ν) ≤ 100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hRaw₁₁
  have hPair₁₁ := dysonSteepPhaseWeightedPair_reverse_bound x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁)
    Z₁ W₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁) μ ν hNorm₁₁
  have hRaw₂₂ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G₁ hG₁ hSrc₁ hTarget₁ d₁ hdL₁ hdU₁
    hr₁ hκ₁ (Or.inl rfl) (by simpa only [one_mul] using hD₁) hScale₁ hSmall₁
    Z₂ W₂ hZU₂ hWU₂
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₂ q)
    (by intro q;simpa only [one_mul] using hW₂ q) hWE₂
  have hNorm₂₂ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) Z₂ W₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)) (μ.prod ν) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) Z₂ W₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p ∂μ.prod ν) ≤ 100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hRaw₂₂
  have hPair₂₂ := dysonSteepPhaseWeightedPair_reverse_bound x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
    Z₂ W₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) μ ν hNorm₂₂
  have hRaw₁₂ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₁ hv₁ hMass₁ hMass₁
    k₁ k₁ hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hZero₁ G₁ hG₁ hSrc₁ hTarget₁ d₁ hdL₁ hdU₁
    hr₁ hκ₁ (Or.inl rfl) (by simpa only [one_mul] using hD₁) hScale₁ hSmall₁
    Z₂ W₁ hZU₂ hWU₁
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₂ q)
    (by intro q;simpa only [one_mul] using hW₁ q) hWE₁
  have hNorm₁₂ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁) Z₂ W₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁)) (μ.prod ν) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁) Z₂ W₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁) p ∂μ.prod ν) ≤ 100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hRaw₁₂
  have hPair₁₂ := dysonSteepPhaseWeightedPair_reverse_bound x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁)
    Z₂ W₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁) μ ν hNorm₁₂
  have hRaw₂₁ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₂ hv₂ hMass₂ hMass₂
    k₂ k₂ hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hZero₂ G₂ hG₂ hSrc₂ hTarget₂ d₂ hdL₂ hdU₂
    hr₂ hκ₂ (Or.inl rfl) (by simpa only [one_mul] using hD₂) hScale₂ hSmall₂
    Z₁ W₂ hZU₁ hWU₂
    (by intro q;simpa only [Complex.ofReal_one,mul_one] using hZ₁ q)
    (by intro q;simpa only [one_mul] using hW₂ q) hWE₂
  have hNorm₂₁ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) Z₁ W₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂)) (μ.prod ν) ∧
      (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) Z₁ W₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) p ∂μ.prod ν) ≤ 100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hRaw₂₁
  have hPair₂₁ := dysonSteepPhaseWeightedPair_reverse_bound x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂)
    Z₁ W₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) μ ν hNorm₂₁
  obtain ⟨hI,hB⟩ := dysonSteepPhaseCycle_integrable_integral_le_square_product_pair_bound x t
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ W₂ Z₁ Z₂
    (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) hW₁ hW₂ hZ₁ hZ₂
    ν μ ν μ (ae_pos_dysonFarPhaseMeasure hP0) (ae_pos_dysonLocalPhaseMeasure P)
    (ae_pos_dysonFarPhaseMeasure hP0) (ae_pos_dysonLocalPhaseMeasure P) (by positivity)
    hPair₁₁.1 hPair₂₂.1 hPair₁₂.1 hPair₂₁.1 hPair₁₁.2 hPair₂₂.2 hPair₁₂.2 hPair₂₁.2
  exact ⟨hI,hB.trans_eq (by ring)⟩

end SecondAscendingLocal
end FirstAscendingLocal
end
end
end AggarwalHuang
