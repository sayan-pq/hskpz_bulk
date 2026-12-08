import AggarwalHuang.DysonMorseActualLocalFarPoint
import AggarwalHuang.DysonMorseUnsquaredPoleBoxIntegral
import AggarwalHuang.FourPoleNearFarComplexDomination
import AggarwalHuang.FourPoleNearFarBoxIntegral
import AggarwalHuang.DysonSteepPhaseCycle
import AggarwalHuang.DysonFarFarScaledPairLogBound

/-! # The actual Gaussian cycle with two adjacent local points -/
namespace AggarwalHuang
open Set Complex Metric Filter MeasureTheory
open scoped Topology
noncomputable section

def dysonMorseTwoAdjacentLocalDenominator
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sᵦ sₐ : ℂ) (p : (ℝ×ℝ)×(ℝ×ℝ)) : ℂ :=
  let w₁ := dysonMorseRay G₁ d p.1.1
  let z₁ := dysonMorseRay G₂ (I*e) p.1.2
  let w₂ := positiveCurveExtension W sᵦ p.2.1
  let z₂ := positiveCurveExtension Z sₐ p.2.2
  (w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂)

def dysonMorseTwoAdjacentLocalNumerator {n : ℕ} (x : Fin n → ℝ)
    (t a b κ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sᵦ sₐ : ℂ) (p : (ℝ×ℝ)×(ℝ×ℝ)) : ℂ :=
  Complex.exp (((-κ*(p.1.1^2+p.1.2^2)/2-p.2.1-p.2.2:ℝ):ℂ))*
    ((deriv (dysonMorseRay G₁ d) p.1.1)*
      (-(deriv (finiteDysonPhase t b x) (positiveCurveExtension W sᵦ p.2.1))⁻¹)*
      (deriv (dysonMorseRay G₂ (I*e)) p.1.2)*
      (deriv (finiteDysonPhase t a x) (positiveCurveExtension Z sₐ p.2.2))⁻¹)

def dysonMorseTwoAdjacentLocalGaussianCycle {n : ℕ} (x : Fin n → ℝ)
    (t a b κ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sᵦ sₐ : ℂ) (p : (ℝ×ℝ)×(ℝ×ℝ)) : ℂ :=
  dysonMorseTwoAdjacentLocalNumerator x t a b κ G₁ G₂ d e W Z sᵦ sₐ p/
    dysonMorseTwoAdjacentLocalDenominator G₁ G₂ d e W Z sᵦ sₐ p

theorem measurable_dysonMorseTwoAdjacentLocalNumerator {n : ℕ} (x : Fin n → ℝ)
    (t a b κ : ℝ) (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sᵦ sₐ : ℂ) :
    Measurable (dysonMorseTwoAdjacentLocalNumerator x t a b κ G₁ G₂ d e W Z sᵦ sₐ) := by
  have hW := measurable_positiveComplexCurveExtension W sᵦ
  have hZ := measurable_positiveComplexCurveExtension Z sₐ
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hV := measurable_deriv (dysonMorseRay G₁ d)
  have hU := measurable_deriv (dysonMorseRay G₂ (I*e))
  unfold dysonMorseTwoAdjacentLocalNumerator
  fun_prop

section Regularity
variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ Q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400) (hQ : 0 ≤ Q)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sᵦ sₐ : ℂ)
include ht hv₁ hv₂ hMass₁ hMass₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂ hQ

theorem continuousOn_dysonMorseTwoAdjacentLocalDenominator :
    let J := Icc (-ρ) ρ
    ContinuousOn (dysonMorseTwoAdjacentLocalDenominator G₁ G₂ d e W Z sᵦ sₐ)
      ((J ×ˢ J) ×ˢ (Ioi Q ×ˢ Ioi Q)) := by
  intro J
  let S := (J ×ˢ J) ×ˢ (Ioi Q ×ˢ Ioi Q)
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hLocalW : ContinuousOn (dysonMorseRay G₁ d) J :=
    continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hd hρ₁
      id continuous_id (fun _ hp => abs_le.mpr hp)
  have hLocalZ : ContinuousOn (dysonMorseRay G₂ (I*e)) J :=
    continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂
      id continuous_id (fun _ hp => abs_le.mpr hp)
  have hA : ContinuousOn (fun p : (ℝ×ℝ)×(ℝ×ℝ) => dysonMorseRay G₁ d p.1.1) S :=
    hLocalW.comp continuous_fst.fst.continuousOn (fun _ hp => hp.1.1)
  have hB : ContinuousOn (fun p : (ℝ×ℝ)×(ℝ×ℝ) => dysonMorseRay G₂ (I*e) p.1.2) S :=
    hLocalZ.comp continuous_fst.snd.continuousOn (fun _ hp => hp.1.2)
  have hC : ContinuousOn (fun p : (ℝ×ℝ)×(ℝ×ℝ) => positiveCurveExtension W sᵦ p.2.1) S :=
    (continuousOn_positiveCurveExtension_Ioi W sᵦ).comp continuous_snd.fst.continuousOn
      (fun _ hp => hQ.trans_lt hp.2.1)
  have hD : ContinuousOn (fun p : (ℝ×ℝ)×(ℝ×ℝ) => positiveCurveExtension Z sₐ p.2.2) S :=
    (continuousOn_positiveCurveExtension_Ioi Z sₐ).comp continuous_snd.snd.continuousOn
      (fun _ hp => hQ.trans_lt hp.2.2)
  exact (((hA.sub hB).mul (hA.sub hD)).mul (hC.sub hB)).mul (hC.sub hD)

theorem aestronglyMeasurable_dysonMorseTwoAdjacentLocalGaussianCycle (κ a b : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-ρ) ρ)
    let ν := (volume : Measure ℝ).restrict (Ioi Q)
    AEStronglyMeasurable (dysonMorseTwoAdjacentLocalGaussianCycle x t a b κ G₁ G₂ d e W Z sᵦ sₐ)
      ((μ.prod μ).prod (ν.prod ν)) := by
  intro μ ν
  have hD := continuousOn_dysonMorseTwoAdjacentLocalDenominator x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂
    hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂ hQ W Z sᵦ sₐ
  have hM : AEStronglyMeasurable (dysonMorseTwoAdjacentLocalDenominator G₁ G₂ d e W Z sᵦ sₐ)
      ((μ.prod μ).prod (ν.prod ν)) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
    exact hD.aestronglyMeasurable ((measurableSet_Icc.prod measurableSet_Icc).prod
      (measurableSet_Ioi.prod measurableSet_Ioi))
  exact ((measurable_dysonMorseTwoAdjacentLocalNumerator x t a b κ G₁ G₂ d e W Z sᵦ sₐ).aemeasurable.div
    hM.aemeasurable).aestronglyMeasurable
end Regularity

theorem integrable_and_integral_exponentialQuarticPoleWeight_two_larger_cutoff
    {P R : ℝ} (hP : 2 ≤ P) (hR : (P^2)⁻¹ ≤ R) :
    let ν := (volume : Measure ℝ).restrict (Ioi R)
    let V (p : ℝ×ℝ) := exponentialQuarticPoleWeight p.1*exponentialQuarticPoleWeight p.2
    Integrable V (ν.prod ν) ∧ 0 ≤ (∫ p,V p ∂ν.prod ν) ∧
      (∫ p,V p ∂ν.prod ν) ≤ (182*Real.log P)^2 := by
  intro ν V
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  obtain ⟨hSmall,hNN,hB⟩ := integrable_and_integral_exponentialQuarticPoleWeight_two hP
  have hSmallOn : IntegrableOn V (Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹)) ((volume : Measure ℝ).prod volume) := by
    simpa only [IntegrableOn,Measure.prod_restrict,V] using hSmall
  have hSub : Ioi R ×ˢ Ioi R ⊆ Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹) :=
    fun _ h => ⟨hR.trans_lt h.1,hR.trans_lt h.2⟩
  have hNonneg : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict
      (Ioi ((P^2)⁻¹) ×ˢ Ioi ((P^2)⁻¹)),0 ≤ V p := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    exact mul_nonneg (exponentialQuarticPoleWeight_nonneg (hε.trans hp.1).le)
      (exponentialQuarticPoleWeight_nonneg (hε.trans hp.2).le)
  have hMon := setIntegral_mono_set hSmallOn hNonneg (Filter.Eventually.of_forall hSub)
  refine ⟨?_,?_,?_⟩
  · simpa only [IntegrableOn,Measure.prod_restrict,ν] using hSmallOn.mono_set hSub
  · apply integral_nonneg_of_ae
    have hQ : ∀ᵐ q ∂ν,0 ≤ q := (ae_restrict_mem measurableSet_Ioi).mono fun _ h => (hε.trans_le hR).trans h |>.le
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ,Measure.quasiMeasurePreserving_snd.ae hQ] with p hp hq
    exact mul_nonneg (exponentialQuarticPoleWeight_nonneg hp) (exponentialQuarticPoleWeight_nonneg hq)
  · have hMon' : (∫ p,V p ∂ν.prod ν) ≤ ∫ p,V p ∂
        ((volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))).prod (volume.restrict (Ioi ((P^2)⁻¹))) := by
      simpa only [ν,Measure.prod_restrict] using hMon
    exact hMon'.trans hB

theorem nearFar_two_adjacent_local_integral_log_eight_budget {P : ℝ} (hP : 2 ≤ P) :
    360000*(8*dysonNearFarLogConstant P)^4*(182*Real.log P)^2 ≤
      1000000000000000000000000000000000000*(Real.log P)^8 := by
  let L := Real.log P
  have hL : (1/2:ℝ) ≤ L := dyson_log_two_le_log_count hP
  have hL0 : 0 ≤ L := by linarith only [hL]
  obtain ⟨hC,hCB⟩ := dysonNearFarLogConstant_bounds hP
  have hC0 : 0 ≤ 8*dysonNearFarLogConstant P := by linarith only [hC]
  have hCUpper : 8*dysonNearFarLogConstant P ≤ 80000*L := by
    change dysonNearFarLogConstant P ≤ 10000*L at hCB
    linarith only [hCB]
  have hPow := pow_le_pow_left₀ hC0 hCUpper 4
  have hScaled := mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ 360000*(182*L)^2)
  have hSq : (1/4:ℝ) ≤ L^2 := by nlinarith only [hL]
  have hLift := mul_le_mul_of_nonneg_right hSq (pow_nonneg hL0 6)
  change 360000*(8*dysonNearFarLogConstant P)^4*(182*L)^2 ≤
    1000000000000000000000000000000000000*L^8
  nlinarith only [hScaled,hLift,pow_nonneg hL0 8]

section Actual
variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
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
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hr : 0 < r) (hκ : 0 < κ)
    (hD₁ : dysonSaddleHessian x u₁ v₁*d^2=((-κ:ℝ):ℂ))
    (hD₂ : dysonSaddleHessian x u₂ v₂*e^2=((-κ:ℝ):ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹) (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ q,0 < (Z q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hWE : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZE : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))

include ht hv₁ hv₂ hMass₁ hMass₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
 hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hr hκ hD₁ hD₂ hScale hSmall₁ hSmall₂
 hWU hZU hWP hZP hWE hZE

set_option maxHeartbeats 1600000 in
theorem norm_dysonMorseTwoAdjacentLocalGaussianCycle_le
    {p : (ℝ×ℝ)×(ℝ×ℝ)} (hp₁ : |p.1.1| ≤ 10*r) (hp₂ : |p.1.2| ≤ 10*r)
    (hq : 100*(P^2)⁻¹ ≤ p.2.1) (hu : 100*(P^2)⁻¹ ≤ p.2.2) :
    ‖dysonMorseTwoAdjacentLocalGaussianCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      κ G₁ G₂ d e W Z (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁) p‖ ≤
      (48*(8*dysonNearFarLogConstant P)^4/r)*
        curvedPoleBoxKernel (dysonMorseRay G₁ d) (dysonMorseRay G₂ (I*e)) p.1*
        (exponentialQuarticPoleWeight p.2.1*exponentialQuarticPoleWeight p.2.2) := by
  have hP0 : 0 < P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hQ0 : 0 < 100*(P^2)⁻¹ := by positivity
  have hq0 : 0 < p.2.1 := hQ0.trans_le hq
  have hu0 : 0 < p.2.2 := hQ0.trans_le hu
  have hdL : (6/7:ℝ) ≤ ‖d‖ := by rw [hd];norm_num
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have heL : (6/7:ℝ) ≤ ‖e‖ := by
    have h := norm_sub_norm_le d e
    rw [hd,norm_sub_rev] at h
    linarith only [h,hNear]
  have hIeL : (6/7:ℝ) ≤ ‖I*e‖ := by simpa only [norm_mul,norm_I,one_mul] using heL
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hAsc : dysonSaddleHessian x u₂ v₂*(I*e)^2=((1*κ:ℝ):ℂ) := by
    rw [mul_pow,I_sq]
    push_cast at hD₂ ⊢
    linear_combination -hD₂
  have hDesc : dysonSaddleHessian x u₁ v₁*d^2=((-1*κ:ℝ):ℂ) := by simpa only [neg_one_mul] using hD₁
  have hZero₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero];positivity
  have hZero₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by
    rw [sub_self,abs_zero];positivity
  have hShift' : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by
    rwa [abs_sub_comm]
  have hLF₁₂ := dysonMorse_near_far_scaled_real_pair_le x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁ hBand₁ hBand₁
    hP hN hT hInv hA hAP hX ha ha hZero₁ G₁ hG₁ hSrc₁ hTarget₁ d hdL hdU hr hκ (Or.inr rfl)
    hDesc hScale hSmall₁ Z hZU
    (by intro q;simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZP q) hZE hp₁ hu
  have hLF₂₁ := dysonMorse_near_far_scaled_real_pair_le x ht hv₂ hv₂ hMass₂ hMass₂ k₂ k₂ hBand₂ hBand₂
    hP hN hT hInv hA hAP hX hb hb hZero₂ G₂ hG₂ hSrc₂ hTarget₂ (I*e) hIeL hIeU hr hκ (Or.inl rfl)
    hAsc hScale hSmall₂ W hWU
    (by intro q;simpa only [one_mul] using hWP q) hWE hp₂ hq
  have hFF := dyson_global_far_far_scaled_pair_uniform_log_bound x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁
    hP2 hN hT hInv hA hAP hX hb ha hShift' W Z hWU hZU hWP hZP ⟨p.2.1,hq0⟩ ⟨p.2.2,hu0⟩ hq hu
  have hWPoint : positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂) p.2.1=W ⟨p.2.1,hq0⟩ :=
    positiveCurveExtension_of_pos W _ hq0
  have hZPoint : positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) p.2.2=Z ⟨p.2.2,hu0⟩ :=
    positiveCurveExtension_of_pos Z _ hu0
  let C := dysonNearFarLogConstant P
  have hC : 1 ≤ C := by have h := (dysonNearFarLogConstant_bounds hP2).1;dsimp only [C];linarith only [h]
  have hCu : (4*C*(1+p.2.2))^2 ≤ (8*C*(1+p.2.1)*(1+p.2.2))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2*(1+p.2.1) by linarith only [hq0])
      (by positivity : 0 ≤ 4*C*(1+p.2.2))
    nlinarith only [h]
  have hCq : (4*C*(1+p.2.1))^2 ≤ (8*C*(1+p.2.1)*(1+p.2.2))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2*(1+p.2.2) by linarith only [hu0])
      (by positivity : 0 ≤ 4*C*(1+p.2.1))
    nlinarith only [h]
  obtain ⟨V,hV,hVB⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁ hp₁
  obtain ⟨U,hU,hUB⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIeU hSmall₂ hp₂
  let E : ℂ := Complex.exp (((-κ*(p.1.1^2+p.1.2^2)/2-p.2.1-p.2.2:ℝ):ℂ))
  have hE : ‖E‖ ≤ Real.exp (-(p.2.1+p.2.2)) := by
    dsimp only [E]
    rw [Complex.norm_exp,Complex.ofReal_re]
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg hκ.le (show 0 ≤ p.1.1^2+p.1.2^2 by positivity)
    nlinarith only [h]
  have hPoint := norm_weighted_fourPole_two_adjacent_local_le E
    (deriv (dysonMorseRay G₁ d) p.1.1)
    (-(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)
      (positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂) p.2.1))⁻¹)
    (deriv (dysonMorseRay G₂ (I*e)) p.1.2)
    ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x)
      (positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) p.2.2))⁻¹)
    (dysonMorseRay G₁ d p.1.1) (positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂) p.2.1)
    (dysonMorseRay G₂ (I*e) p.1.2) (positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) p.2.2)
    hr hq0 hu0 hC (hV.deriv ▸ hVB) (hU.deriv ▸ hUB)
    (hLF₁₂.trans hCu)
    (by simpa only [norm_neg,norm_sub_rev,mul_comm,mul_left_comm,mul_assoc] using hLF₂₁.trans hCq)
    (by simpa only [norm_neg,hWPoint,hZPoint] using hFF) hE
  simpa only [dysonMorseTwoAdjacentLocalGaussianCycle,dysonMorseTwoAdjacentLocalNumerator,
    dysonMorseTwoAdjacentLocalDenominator,E,C,curvedPoleBoxKernel,mul_div_assoc,mul_assoc] using hPoint

set_option maxHeartbeats 1600000 in
theorem dysonMorse_two_adjacent_local_cycle_integrable_integral_le_log_eight
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 10*r) :
    let K := dysonMorseTwoAdjacentLocalGaussianCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      κ G₁ G₂ d e W Z (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    let ν := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
    Integrable K ((μ.prod μ).prod (ν.prod ν)) ∧
      (∫ p,‖K p‖ ∂(μ.prod μ).prod (ν.prod ν)) ≤
        1000000000000000000000000000000000000*(Real.log P)^8 := by
  intro K μ ν
  let U := curvedPoleBoxKernel (dysonMorseRay G₁ d) (dysonMorseRay G₂ (I*e))
  let V := fun p : ℝ×ℝ => exponentialQuarticPoleWeight p.1*exponentialQuarticPoleWeight p.2
  let C := dysonNearFarLogConstant P
  let D := 48*(8*C)^4/r
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hQ0 : 0 < 100*(P^2)⁻¹ := by positivity
  have hCut : (P^2)⁻¹ ≤ 100*(P^2)⁻¹ := by
    have hε : 0 ≤ (P^2)⁻¹ := by positivity
    linarith only [hε]
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hKMeas : AEStronglyMeasurable K ((μ.prod μ).prod (ν.prod ν)) :=
    aestronglyMeasurable_dysonMorseTwoAdjacentLocalGaussianCycle x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂
      hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hdU he hSmall₁ hSmall₂ hQ0.le W Z
      (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁) κ _ _
  have hDom : ∀ᵐ p ∂(μ.prod μ).prod (ν.prod ν),‖K p‖ ≤ D*U p.1*V p.2 := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_Icc.prod measurableSet_Icc).prod
      (measurableSet_Ioi.prod measurableSet_Ioi))] with p hp
    exact norm_dysonMorseTwoAdjacentLocalGaussianCycle_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂
      hd hNear he hr hκ hD₁ hD₂ hScale hSmall₁ hSmall₂ W Z hWU hZU hWP hZP hWE hZE
      (abs_le.mpr hp.1.1) (abs_le.mpr hp.1.2) hp.2.1.le hp.2.2.le
  have hLocal := (dysonMorse_local_unsquared_poles_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂
    hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he (by positivity : 0 < 10*r) hSmall₁ hSmall₂ hCenters).1
  obtain ⟨hV,hVN,hVB⟩ := integrable_and_integral_exponentialQuarticPoleWeight_two_larger_cutoff hP2 hCut
  obtain ⟨hI,hB⟩ := integrable_and_integral_norm_le_prod_majorant (μ.prod μ) (ν.prod ν)
    hLocal.1 hV hKMeas hDom
  have hC0 : 0 ≤ C := by
    have h := (dysonNearFarLogConstant_bounds hP2).1
    dsimp only [C]
    linarith only [h]
  have hD0 : 0 ≤ D := by dsimp only [D];positivity
  have hCompare := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLocal.2 hD0) hVN
  have hCancel : D*(750*(10*r))=360000*(8*C)^4 := by
    dsimp only [D]
    field_simp [hr.ne']
    ring
  rw [hCancel] at hCompare
  have hRate := mul_le_mul_of_nonneg_left hVB (by positivity : 0 ≤ 360000*(8*C)^4)
  exact ⟨hI,((hB.trans hCompare).trans hRate).trans (nearFar_two_adjacent_local_integral_log_eight_budget hP2)⟩

end Actual

end
end AggarwalHuang
