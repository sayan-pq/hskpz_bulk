import AggarwalHuang.DysonMorseThreeLocalKernel
import AggarwalHuang.DysonMorseActualLocalFarPoint
import AggarwalHuang.DysonMorseUnsquaredPoleBoxIntegral
import AggarwalHuang.FourPoleNearFarComplexDomination
import AggarwalHuang.FourPoleNearFarBoxIntegral

/-!
# The actual three-local Gaussian cycle has a logarithmic integral bound

Both exterior edges use their genuine inverse-phase disks. The two
remaining local poles stay unsquared and use the constructed shifted
Morse geometry. Every integrability and pointwise estimate is derived
from the actual source, chart and global branch data.
-/

namespace AggarwalHuang

open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem dysonMorse_three_local_gaussian_integrable_integral_le_log_eight {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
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
    (hSrc₁ : G₁.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : closedBall 0 (v₂/1600) ⊆ G₂.target)
    (d e : ℂ) (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hr : 0 < r) (hκ : 0 < κ)
    (hD : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hE : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹)
    (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 10*r)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ q,0 < (Z q).im)
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₁ v₁))) :
    let K := dysonMorseThreeLocalGaussianCycle x t (dysonGraphEdge t x u₁ v₁) κ G₁ G₂ d e Z (stieltjesSpectralPoint u₁ v₁)
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    let ν := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
    Integrable K ((μ.prod (μ.prod μ)).prod ν) ∧
      (∫ p,‖K p‖ ∂(μ.prod (μ.prod μ)).prod ν) ≤
        1000000000000000000000000000000000000*(Real.log P)^8 := by
  intro K μ ν
  let C := dysonNearFarLogConstant P
  let U := curvedSharedPoleBoxKernel (dysonMorseRay G₂ (I*e)) (dysonMorseRay G₁ d) (dysonMorseRay G₂ e)
  have hP2 : 2 ≤ P := (by norm_num : (2:ℝ)≤100000).trans hP
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hQ : 0 < 100*(P^2)⁻¹ := by positivity
  have hCut : (P^2)⁻¹ ≤ 100*(P^2)⁻¹ := by linarith only [hε]
  have hdUpper : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hdLower : (6/7:ℝ) ≤ ‖d‖ := by rw [hd];norm_num
  have heLower : (6/7:ℝ) ≤ ‖e‖ := norm_direction_lower_of_near_unit hd hNear
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hD' : dysonSaddleHessian x u₁ v₁*d^2=(((-1:ℝ)*κ:ℝ):ℂ) := by simpa only [neg_one_mul,Complex.ofReal_neg] using hD
  have hE' : dysonSaddleHessian x u₂ v₂*e^2=(((-1:ℝ)*κ:ℝ):ℂ) := by simpa only [neg_one_mul,Complex.ofReal_neg] using hE
  have hZPhase' (q : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(((-1:ℝ)*q.val:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZPhase q
  have hC : 1 ≤ C := (by norm_num : (1:ℝ)≤11).trans (dysonNearFarLogConstant_bounds hP2).1
  have hKMeas : AEStronglyMeasurable K ((μ.prod (μ.prod μ)).prod ν) :=
    aestronglyMeasurable_dysonMorseThreeLocalGaussianCycle x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂
      hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hdUpper he hSmall₁ hSmall₂ hQ.le Z _ κ _
  have hUData := (dysonMorse_local_unsquared_poles_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he
      (by positivity : 0 < 10*r) hSmall₁ hSmall₂ hCenters).2
  change Integrable U (μ.prod (μ.prod μ)) ∧
    (∫ p,U p ∂μ.prod (μ.prod μ)) ≤ 135000*(10*r) at hUData
  have hGFull := integrableOn_exponentialQuarticPoleWeight hε
  have hG : Integrable exponentialQuarticPoleWeight ν := hGFull.mono_set (fun _ hq => hCut.trans_lt (mem_Ioi.mp hq))
  have hGN : 0 ≤ ∫ q,exponentialQuarticPoleWeight q ∂ν := integral_exponentialQuarticPoleWeight_nonneg hQ
  have hGB : (∫ q,exponentialQuarticPoleWeight q ∂ν) ≤ 182*Real.log P := by
    have hN : ∀ᵐ q ∂volume.restrict (Ioi ((P^2)⁻¹)),0 ≤ exponentialQuarticPoleWeight q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact exponentialQuarticPoleWeight_nonneg (hε.trans hq).le
    have h := setIntegral_mono_set hGFull hN
      (Filter.Eventually.of_forall fun q (hq : q ∈ Ioi (100*(P^2)⁻¹)) => hCut.trans_lt (mem_Ioi.mp hq))
    exact h.trans (integral_exponentialQuarticPoleWeight_le_log hP2)
  have hDomain : ∀ᵐ p : (ℝ×(ℝ×ℝ))×ℝ ∂(μ.prod (μ.prod μ)).prod ν,
      p.1.1 ∈ Icc (-(10*r)) (10*r) ∧ p.1.2.1 ∈ Icc (-(10*r)) (10*r) ∧
        p.1.2.2 ∈ Icc (-(10*r)) (10*r) ∧ p.2 ∈ Ioi (100*(P^2)⁻¹) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      ((measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).prod measurableSet_Ioi)] with p hp
    exact ⟨hp.1.1,hp.1.2.1,hp.1.2.2,hp.2⟩
  have hDom : ∀ᵐ p ∂(μ.prod (μ.prod μ)).prod ν,
      ‖K p‖ ≤ (36*(4*C)^4/r)*U p.1*exponentialQuarticPoleWeight p.2 := by
    filter_upwards [hDomain] with p hp
    have hq : 0 < p.2 := hQ.trans hp.2.2.2
    have hqCut : 100*(P^2)⁻¹ ≤ p.2 := hp.2.2.2.le
    have hp₁ : |p.1.2.1| ≤ 10*r := abs_le.mpr hp.2.1
    have hp₂ : |p.1.2.2| ≤ 10*r := abs_le.mpr hp.2.2.1
    have hps : |p.1.1| ≤ 10*r := abs_le.mpr hp.1
    have hPair₁ := dysonMorse_near_far_scaled_real_pair_le x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁ hBand₁ hBand₁
      hP hN hT hInv hA hAP hX ha ha (by simp only [sub_self,abs_zero];positivity)
      G₁ hG₁ hSrc₁ hTarget₁ d hdLower hdUpper hr hκ (Or.inr rfl) hD' hScale hSmall₁
      Z hZUpper hZPhase' hZEndpoint hp₁ hqCut
    have hPair₂ := dysonMorse_near_far_scaled_real_pair_le x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁ hBand₂ hBand₁
      hP hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift)
      G₂ hG₂ hSrc₂ hTarget₂ e heLower he hr hκ (Or.inr rfl) hE' hScale hSmall₂
      Z hZUpper hZPhase' hZEndpoint hp₂ hqCut
    obtain ⟨V₁,hV₁,hN₁⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hdUpper hSmall₁ hp₁
    obtain ⟨V₂,hV₂,hN₂⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hSmall₂ hp₂
    obtain ⟨U₁,hU₁,hNU⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hSmall₂ hps
    have hBound := norm_weighted_fourPole_three_local_le
      (Complex.exp (((-κ*(p.1.2.1^2+p.1.2.2^2+p.1.1^2)/2-p.2:ℝ):ℂ)))
      (deriv (dysonMorseRay G₁ d) p.1.2.1) (deriv (dysonMorseRay G₂ e) p.1.2.2)
      (deriv (dysonMorseRay G₂ (I*e)) p.1.1)
      ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x)
        (positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) p.2))⁻¹)
      (dysonMorseRay G₁ d p.1.2.1) (dysonMorseRay G₂ e p.1.2.2)
      (dysonMorseRay G₂ (I*e) p.1.1) (positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) p.2)
      hr hq hC (by rwa [hV₁.deriv]) (by rwa [hV₂.deriv]) (by rwa [hU₁.deriv])
      hPair₁ hPair₂ (norm_dysonMorseThreeLocal_phase_weight_le hκ.le p)
    simpa only [K,U,dysonMorseThreeLocalGaussianCycle,dysonMorseThreeLocalNumerator,
      dysonMorseThreeLocalDenominator,curvedSharedPoleBoxKernel,mul_div_assoc] using hBound
  obtain ⟨hI,hBound⟩ := integrable_and_integral_norm_le_prod_majorant (μ.prod (μ.prod μ)) ν
    hUData.1 hG hKMeas hDom
  have hCompare := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hUData.2 (by positivity : 0 ≤ 36*(4*C)^4/r)) hGN
  have hCancel : 36*(4*C)^4/r*(135000*(10*r))=48600000*(4*C)^4 := by
    field_simp [hr.ne']
    ring
  rw [hCancel] at hCompare
  have hBefore := (hBound.trans hCompare).trans (mul_le_mul_of_nonneg_left hGB
    (by positivity : 0 ≤ 48600000*(4*C)^4))
  refine ⟨hI,hBefore.trans ?_⟩
  let L := Real.log P
  have hL : (1/2:ℝ) ≤ L := dyson_log_two_le_log_count hP2
  have hL0 : 0 ≤ L := by linarith only [hL]
  obtain ⟨hC11,hCB⟩ := dysonNearFarLogConstant_bounds hP2
  change C ≤ 10000*L at hCB
  have hPow := pow_le_pow_left₀ (by change 0 ≤ 4*C;linarith only [hC11])
    (show 4*C ≤ 40000*L by linarith only [hCB]) 4
  have hScaled := mul_le_mul_of_nonneg_right hPow (by positivity : 0 ≤ 48600000*182*L)
  have hLCube : (1/8:ℝ) ≤ L^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hL 3
    norm_num at h
    exact h
  have hLift := mul_le_mul_of_nonneg_right hLCube (pow_nonneg hL0 5)
  change 48600000*(4*C)^4*(182*L) ≤ 1000000000000000000000000000000000000*L^8
  nlinarith only [hScaled,hLift,pow_nonneg hL0 8]

end
end AggarwalHuang
