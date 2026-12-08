import AggarwalHuang.DysonStraightCrossCoreLeftBranchBound
import AggarwalHuang.DysonStraightCrossCoreLeftEndpointLogBound
import AggarwalHuang.DysonNativeExteriorCountContinuity
import AggarwalHuang.NativeCoreFarEndpointLogIntegrability
import AggarwalHuang.NativeRealStartedCoreFarIdentity
import AggarwalHuang.DysonCappedFarVelocityBound

/-! # The genuine straight cross-core to common-left count divided difference has a source bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3600000

theorem eventually_dyson_straight_cross_core_left_exterior_divided_difference_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 8000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ p,0 < (S₁ p).im) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hOwn₁ : ∀ p,(D₁.graph.path (S₁ p).im).re<(S₁ p).re ↔ 0 < p)
    (hOwn₂ : ∀ p,(D₂.graph.path (S₂ p).im).re<(S₂ p).re ↔ 0 < p)
    {A : ℝ} (hN : criticalCount m ≤ P) (hT : t ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hLeft₂ : Tendsto (fun p => (S₂ p).re) atBot atBot) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
    ∀ᶠ T : ℝ in atTop,
      ∀ (_C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀ c : ℝ,u₁+4*r₁<c → u₂+4*r₂<c →
        (∀ q ∈ Icc (-T-1) (-r₂),(C₂.leftArc.path q).re<c) →
      ∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ →
      ‖nativeReflectedDividedDifferencePair K C₂.leftArc (fun z => I*dysonVerticalCountKernel x t E c z)‖ ≤
        (10^33:ℝ)*(Real.log P)^5 := by
  intro r₁ r₂ K
  have hP' : 1000000 ≤ P := by linarith only [hP]
  have hr₁ : 0 < r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP] : 0 < P)).1
  have hr₂ : 0 < r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP] : 0 < P)).1
  have hGeo := dyson_straight_cross_core_source_geometry x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ k₁ k₂
    hBand₁ hBand₂ hP' hInv hShift hCenters S₁ S₂ hS₁ hS₂.continuous hZero₁ hZero₂ hUpper₁ hUpper₂
    hPhase₁ hPhase₂ hOwn₁ hOwn₂
  have hGap := hGeo.2.2.2.1
  change (r₁+r₂)/5 ≤ (S₁ r₁).re-(S₂ (-r₂)).re at hGap
  have hRe : (S₂ (-r₂)).re<(S₁ r₁).re := by linarith only [hGap,hr₁,hr₂]
  have hLocal : ‖S₁ r₁-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*r₂ := by
    simpa only [K,straightDysonContourArc_end] using (hGeo.1 1 ⟨by norm_num,le_rfl⟩).2.2
  have hBranch := eventually_dyson_straight_cross_core_left_exterior_branch_bound x ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters S₁ S₂ hS₁ hS₂ hSD₂
    hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hA hAP hX ha hb hLeft₂
  have hEndpoint := eventually_dyson_straight_cross_core_left_fixed_endpoint_log_bounds x ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k₁ k₂ hBand₁ hBand₂ hP' hInv hShift hCenters S₁ S₂ hS₁ hS₂ hSD₂
    hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hA hAP hX ha hb
  have hLT := hLeft₂.comp tendsto_neg_atTop_atBot
  filter_upwards [hBranch,hEndpoint,hLT.eventually (eventually_lt_atBot (S₂ (-r₂)).re),
    hLT.eventually (eventually_lt_atBot (-A-1))] with T hBranch hEndpoint hRemote hFar
  intro C₁ C₂ c hc₁ hc₂ hExterior E hE
  change (S₂ (-T)).re< -A-1 at hFar
  let Q := fun z => I*dysonVerticalCountKernel x t E c z
  have hOrder : -T-1 ≤ -r₂ := by linarith only [C₂.order]
  have hBase (e f : Bool) := D₂.straight_core_left_signed_cauchy_integrable_and_avoidance k₂ hBand₂ hP
    S₂ hS₂.continuous hZero₂ hUpper₂ hPhase₂ hOwn₂ (S₁ r₁) (hUpper₁ r₁) hLocal hRe
    T D₁.graph D₂.graph C₂ hRemote e f
  have hKN (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (i : Fin (m+1)) : K.path q ≠ (x i:ℂ) := by
    intro he
    exact (hGeo.1 q hq).1.ne' (by rw [he];exact Complex.ofReal_im _)
  have hKR (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (K.path q).re<c := by
    have h := Complex.re_le_norm (K.path q-stieltjesSpectralPoint u₂ v₂)
    simp only [Complex.sub_re,stieltjesSpectralPoint_re] at h
    have hG := (hGeo.1 q hq).2.2
    change ‖K.path q-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*r₂ at hG
    linarith only [h,hG,hc₂,hr₂]
  have hVN (q : ℝ) (hq : q ∈ Icc (-T-1) (-r₂)) (i : Fin (m+1)) : C₂.leftArc.path q ≠ (x i:ℂ) := by
    by_cases hCap : q ≤ -T
    · rw [C₂.left_cap q ⟨hq.1,hCap⟩]
      intro he
      have h := congrArg Complex.re he
      simp only [verticalLinePoint_re,Complex.ofReal_re] at h
      have hLo := (abs_le.mp (hX i)).1
      linarith only [hFar,h,hLo]
    · rw [C₂.left_radial q ⟨(lt_of_not_ge hCap).le,hq.2⟩]
      intro he
      exact (hUpper₂ q).ne' (by rw [he];exact Complex.ofReal_im _)
  have hCN {z : ℂ} (hz : ∀ i,z ≠ (x i:ℂ)) : ∀ i,conj z ≠ (x i:ℂ) := by
    intro i he
    apply hz i
    simpa only [Complex.conj_conj,Complex.conj_ofReal] using congrArg conj he
  have hKU := K.continuousOn_exterior_count_of_image_avoids x ht E c hKR hKN
  have hVU := C₂.leftArc.continuousOn_exterior_count_of_image_avoids x ht E c hExterior hVN
  have hKC := K.conjugate.continuousOn_exterior_count_of_image_avoids x ht E c
    (fun q hq => by simpa only [DysonContourArc.conjugate,Complex.conj_re] using hKR q hq)
    (fun q hq => hCN (hKN q hq))
  have hVC := C₂.leftArc.conjugate.continuousOn_exterior_count_of_image_avoids x ht E c
    (fun q hq => by simpa only [DysonContourArc.conjugate,Complex.conj_re] using hExterior q hq)
    (fun q hq => hCN (hVN q hq))
  have hUB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc (0:ℝ) 1),‖K.velocity q‖ ≤ B :=
    ⟨‖S₁ r₁-S₂ (-r₂)‖,ae_of_all _ fun _ => le_rfl⟩
  have hVB := (C₂.exists_ae_velocity_bounds hS₂ hSD₂).1
  have hReal : (C₂.leftArc.path (-T-1)).im=0 := by rw [C₂.left_start];exact Complex.ofReal_im _
  have hData := hEndpoint C₁ C₂ c hc₁ hc₂ hExterior E hE
  have hHU (e : Bool) : ContinuousOn Q ((if e then K.conjugate else K).path '' Icc (0:ℝ) 1) := by
    cases e
    · exact hKU
    · exact hKC
  have hNonreal (e : Bool) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
      ((if e then K.conjugate else K).path p).im ≠ 0 := by
    cases e
    · exact (hGeo.1 p hp).1.ne'
    · exact neg_ne_zero.mpr (hGeo.1 p hp).1.ne'
  have hLog := hData.endpointLogIntegrable (by norm_num) hReal hHU hNonreal
  have hIdentity := native_reflected_core_far_pair_eq_fixed_endpoints_and_defect (by norm_num) hOrder K C₂.leftArc
    hUB hVB Q hKU hVU hKC hVC (fun e f => (hBase e f).1) (fun e f => (hBase e f).2.1) hReal hLog
  have hEndpointNorm := hData.norm_le (by norm_num) hOrder
  have hBranchNorm := hBranch C₁ C₂ c hExterior E hE
  have hNorm : ‖nativeReflectedDividedDifferencePair K C₂.leftArc Q‖ ≤
      64*((8*10^25:ℝ)*(Real.log P)^4+1)+
        (8*((10^31:ℝ)*(Real.log P)^5+1)+4*(10000000*Real.log P)) := by
    rw [hIdentity]
    exact (norm_sub_le _ _).trans (by simpa only [norm_neg] using add_le_add hBranchNorm hEndpointNorm)
  apply hNorm.trans
  have hP0 : 0 < P := by linarith only [hP]
  have hLogOne : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hPow4 : (Real.log P)^4 ≤ (Real.log P)^5 := by
    calc
      _ = (Real.log P)^4*1 := (mul_one _).symm
      _ ≤ (Real.log P)^4*Real.log P := mul_le_mul_of_nonneg_left hLogOne (by positivity)
      _ = _ := (pow_succ _ 4).symm
  have hPow1 : Real.log P ≤ (Real.log P)^5 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hLogOne : (1:ℝ)≤(Real.log P)^4) (by linarith only [hLogOne] : 0 ≤ Real.log P)
    convert h using 1 <;> ring
  have hPow5 : (1:ℝ) ≤ (Real.log P)^5 := one_le_pow₀ hLogOne
  nlinarith only [hPow4,hPow1,hPow5]

end
end AggarwalHuang
