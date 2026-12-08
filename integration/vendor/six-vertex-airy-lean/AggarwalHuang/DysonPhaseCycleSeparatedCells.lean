import AggarwalHuang.DysonPhaseLocalFarPairIntegral
import AggarwalHuang.DysonMixedSteepPolePairLogFour
import AggarwalHuang.PolePairCutoffMonotonicity
import AggarwalHuang.DysonSteepCycleProductMeasures

/-! # Actual phase cycles with one or two descending coordinates in the local core -/
namespace AggarwalHuang
open Set Complex Filter MeasureTheory
open scoped Topology
noncomputable section

def dysonLocalPhaseMeasure (P : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 (100*(P^2)⁻¹))

def dysonFarPhaseMeasure (P : ℝ) : Measure ℝ :=
  volume.restrict (Ioi (100*(P^2)⁻¹))

instance dysonLocalPhaseMeasure_sfinite (P : ℝ) : SFinite (dysonLocalPhaseMeasure P) := by
  unfold dysonLocalPhaseMeasure
  infer_instance

instance dysonFarPhaseMeasure_sfinite (P : ℝ) : SFinite (dysonFarPhaseMeasure P) := by
  unfold dysonFarPhaseMeasure
  infer_instance

theorem ae_pos_dysonLocalPhaseMeasure (P : ℝ) : ∀ᵐ q ∂dysonLocalPhaseMeasure P,0 < q :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.1

theorem ae_pos_dysonFarPhaseMeasure {P : ℝ} (hP : 0 < P) : ∀ᵐ q ∂dysonFarPhaseMeasure P,0 < q := by
  have hQ : 0 < 100*(P^2)⁻¹ := by positivity
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ h => hQ.trans h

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

section FirstLocal
variable (G₁ : OpenPartialHomeomorph ℂ ℂ) {d₁ : ℂ} {r₁ κ₁ : ℝ}
  (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
  (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
  (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
  (hdL₁ : (6/7:ℝ) ≤ ‖d₁‖) (hdU₁ : ‖d₁‖ ≤ 8/7)
  (hr₁ : 0 < r₁) (hκ₁ : 0 < κ₁)
  (hD₁ : dysonSaddleHessian x u₁ v₁*d₁^2=((-κ₁:ℝ):ℂ))
  (hScale₁ : κ₁*r₁^2/2=(P^2)⁻¹) (hSmall₁ : 10*r₁ ≤ v₁/6400)

include ht hv₁ hv₂ hMass₁ hMass₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
 hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂ hZE₁ hZE₂
 hG₁ hSrc₁ hTarget₁ hdL₁ hdU₁ hr₁ hκ₁ hD₁ hScale₁ hSmall₁

/-- Only the first descending phase coordinate lies below the local cutoff. -/
theorem dyson_phase_cycle_one_local_integrable_integral_le_log_eight
    (hWE₂ : Tendsto W₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let F := dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := dysonLocalPhaseMeasure P
    let ν := dysonFarPhaseMeasure P
    Integrable F ((μ.prod ν).prod (ν.prod ν)) ∧
      (∫ p,‖F p‖ ∂(μ.prod ν).prod (ν.prod ν)) ≤ 10000000000000000000000000000*(Real.log P)^8 := by
  intro F μ ν
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hZero : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  have hZero₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero]
    positivity
  have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  have hD : dysonSaddleHessian x u₁ v₁*d₁^2=((-1*κ₁:ℝ):ℂ) := by simpa only [neg_one_mul] using hD₁
  have hLF₁₁ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G₁ hG₁ hSrc₁ hTarget₁ d₁ hdL₁ hdU₁
    hr₁ hκ₁ (Or.inr rfl) hD hScale₁ hSmall₁ W₁ Z₁ hWU₁ hZU₁
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₁ q)
    (by intro q;simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ₁ q) hZE₁
  have hLF₁₂ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₁ hv₁ hMass₁ hMass₁
    k₁ k₁ hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hZero G₁ hG₁ hSrc₁ hTarget₁ d₁ hdL₁ hdU₁
    hr₁ hκ₁ (Or.inr rfl) hD hScale₁ hSmall₁ W₁ Z₂ hWU₁ hZU₂
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₁ q)
    (by intro q;simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ₂ q) hZE₂
  have hFF₂₂ := dyson_mixed_steep_pole_pair_cutoff_integral_le_log_four x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP2 hN hT hInv hA hAP hX hb ha hShift' W₂ Z₂ hWU₂ hZU₂ hW₂ hZ₂ hWE₂ hZE₂
  have hFF₂₁ := dyson_mixed_steep_pole_pair_cutoff_integral_le_log_four x ht hv₂ hv₂ hMass₂ hMass₂
    k₂ k₂ hBand₂ hBand₂ hP2 hN hT hInv hA hAP hX hb hb hZero₂ W₂ Z₁ hWU₂ hZU₁ hW₂ hZ₁ hWE₂ hZE₁
  have hCut : (P^2)⁻¹ ≤ 100*(P^2)⁻¹ := by
    have : 0 ≤ (P^2)⁻¹ := by positivity
    linarith
  have hPair₂₂ := integrable_pair_larger_cutoff_and_integral_le hCut
    (dysonSteepPhaseWeightedPair_nonneg x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) W₂ Z₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)) hFF₂₂.1
  have hPair₂₁ := integrable_pair_larger_cutoff_and_integral_le hCut
    (dysonSteepPhaseWeightedPair_nonneg x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) W₂ Z₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂)) hFF₂₁.1
  have h₁₁ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ Z₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)) (μ.prod ν) := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hLF₁₁.1
  have h₁₂ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁) W₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁)) (μ.prod ν) := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hLF₁₂.1
  have hB₁₁ : (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ Z₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p ∂μ.prod ν) ≤
      100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,Measure.prod_restrict] using hLF₁₁.2
  have hB₁₂ : (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁) W₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁) p ∂μ.prod ν) ≤
      100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,Measure.prod_restrict] using hLF₁₂.2
  have hB₂₂ : (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) W₂ Z₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁) p ∂ν.prod ν) ≤
      100000000000000*(Real.log P)^4 :=
    hPair₂₂.2.trans (hFF₂₂.2.trans (mul_le_mul_of_nonneg_right (by norm_num : (10000000000:ℝ) ≤ 100000000000000)
      (by positivity : 0 ≤ (Real.log P)^4)))
  have hB₂₁ : (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) W₂ Z₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) p ∂ν.prod ν) ≤
      100000000000000*(Real.log P)^4 :=
    hPair₂₁.2.trans (hFF₂₁.2.trans (mul_le_mul_of_nonneg_right (by norm_num : (10000000000:ℝ) ≤ 100000000000000)
      (by positivity : 0 ≤ (Real.log P)^4)))
  obtain ⟨hI,hB⟩ := dysonSteepPhaseCycle_integrable_integral_le_square_product_pair_bound x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    hW₁ hW₂ hZ₁ hZ₂ μ ν ν ν (ae_pos_dysonLocalPhaseMeasure P) (ae_pos_dysonFarPhaseMeasure hP0)
    (ae_pos_dysonFarPhaseMeasure hP0) (ae_pos_dysonFarPhaseMeasure hP0) (by positivity)
    h₁₁ hPair₂₂.1 h₁₂ hPair₂₁.1 hB₁₁ hB₂₂ hB₁₂ hB₂₁
  refine ⟨hI,hB.trans_eq ?_⟩
  ring

section SecondLocal
variable (G₂ : OpenPartialHomeomorph ℂ ℂ) {d₂ : ℂ} {r₂ κ₂ : ℝ}
  (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
  (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
  (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
  (hdL₂ : (6/7:ℝ) ≤ ‖d₂‖) (hdU₂ : ‖d₂‖ ≤ 8/7)
  (hr₂ : 0 < r₂) (hκ₂ : 0 < κ₂)
  (hD₂ : dysonSaddleHessian x u₂ v₂*d₂^2=((-κ₂:ℝ):ℂ))
  (hScale₂ : κ₂*r₂^2/2=(P^2)⁻¹) (hSmall₂ : 10*r₂ ≤ v₂/6400)

include hG₂ hSrc₂ hTarget₂ hdL₂ hdU₂ hr₂ hκ₂ hD₂ hScale₂ hSmall₂

/-- Both descending phase coordinates lie below the local cutoff. -/
theorem dyson_phase_cycle_two_descending_local_integrable_integral_le_log_eight :
    let F := dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := dysonLocalPhaseMeasure P
    let ν := dysonFarPhaseMeasure P
    Integrable F ((μ.prod ν).prod (μ.prod ν)) ∧
      (∫ p,‖F p‖ ∂(μ.prod ν).prod (μ.prod ν)) ≤ 10000000000000000000000000000*(Real.log P)^8 := by
  intro F μ ν
  have hP0 : 0 < P := by linarith only [hP]
  have hZero₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero];positivity
  have hZero₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero];positivity
  have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  have hD₁' : dysonSaddleHessian x u₁ v₁*d₁^2=((-1*κ₁:ℝ):ℂ) := by simpa only [neg_one_mul] using hD₁
  have hD₂' : dysonSaddleHessian x u₂ v₂*d₂^2=((-1*κ₂:ℝ):ℂ) := by simpa only [neg_one_mul] using hD₂
  have hLF₁₁ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G₁ hG₁ hSrc₁ hTarget₁ d₁ hdL₁ hdU₁
    hr₁ hκ₁ (Or.inr rfl) hD₁' hScale₁ hSmall₁ W₁ Z₁ hWU₁ hZU₁
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₁ q)
    (by intro q;simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ₁ q) hZE₁
  have hLF₁₂ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₁ hv₁ hMass₁ hMass₁
    k₁ k₁ hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hZero₁ G₁ hG₁ hSrc₁ hTarget₁ d₁ hdL₁ hdU₁
    hr₁ hκ₁ (Or.inr rfl) hD₁' hScale₁ hSmall₁ W₁ Z₂ hWU₁ hZU₂
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₁ q)
    (by intro q;simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ₂ q) hZE₂
  have hLF₂₂ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha hShift' G₂ hG₂ hSrc₂ hTarget₂ d₂ hdL₂ hdU₂
    hr₂ hκ₂ (Or.inr rfl) hD₂' hScale₂ hSmall₂ W₂ Z₂ hWU₂ hZU₂
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₂ q)
    (by intro q;simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ₂ q) hZE₂
  have hLF₂₁ := dyson_phase_local_far_pair_integrable_integral_le_log_four x ht hv₂ hv₂ hMass₂ hMass₂
    k₂ k₂ hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hZero₂ G₂ hG₂ hSrc₂ hTarget₂ d₂ hdL₂ hdU₂
    hr₂ hκ₂ (Or.inr rfl) hD₂' hScale₂ hSmall₂ W₂ Z₁ hWU₂ hZU₁
    (by intro q;simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hW₂ q)
    (by intro q;simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ₁ q) hZE₁
  have h₁₁ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ Z₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)) (μ.prod ν) := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hLF₁₁.1
  have h₁₂ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁) W₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁)) (μ.prod ν) := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hLF₁₂.1
  have h₂₂ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) W₂ Z₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)) (μ.prod ν) := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hLF₂₂.1
  have h₂₁ : Integrable (dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) W₂ Z₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂)) (μ.prod ν) := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,IntegrableOn,Measure.prod_restrict] using hLF₂₁.1
  have hB₁₁ : (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ Z₁ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p ∂μ.prod ν) ≤
      100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,Measure.prod_restrict] using hLF₁₁.2
  have hB₁₂ : (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₁ v₁) W₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₁ v₁) p ∂μ.prod ν) ≤
      100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,Measure.prod_restrict] using hLF₁₂.2
  have hB₂₂ : (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁) W₂ Z₂ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁) p ∂μ.prod ν) ≤
      100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,Measure.prod_restrict] using hLF₂₂.2
  have hB₂₁ : (∫ p,dysonSteepPhaseWeightedPair x t (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₂ v₂) W₂ Z₁ (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₂ v₂) p ∂μ.prod ν) ≤
      100000000000000*(Real.log P)^4 := by
    simpa only [μ,ν,dysonLocalPhaseMeasure,dysonFarPhaseMeasure,Measure.prod_restrict] using hLF₂₁.2
  obtain ⟨hI,hB⟩ := dysonSteepPhaseCycle_integrable_integral_le_square_product_pair_bound x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    hW₁ hW₂ hZ₁ hZ₂ μ ν μ ν (ae_pos_dysonLocalPhaseMeasure P) (ae_pos_dysonFarPhaseMeasure hP0)
    (ae_pos_dysonLocalPhaseMeasure P) (ae_pos_dysonFarPhaseMeasure hP0) (by positivity)
    h₁₁ h₂₂ h₁₂ h₂₁ hB₁₁ hB₂₂ hB₁₂ hB₂₁
  refine ⟨hI,hB.trans_eq ?_⟩
  ring

end SecondLocal
end FirstLocal
end
end
end AggarwalHuang
