import AggarwalHuang.DysonStraightCrossCoreLeftDividedDifferenceBound
import AggarwalHuang.DysonStraightCrossCoreRightCoupledDividedDifferenceBound
import AggarwalHuang.DysonStraightCrossCoreDifferenceBound
import AggarwalHuang.DysonExteriorCountPairAlgebra
import AggarwalHuang.DysonExteriorCountThreeCurrent
import AggarwalHuang.DysonHybridCappedOppositeCountBound
import AggarwalHuang.DysonExteriorCountClosedDifferenceBound

/-! # The true three-piece source current controls the coupled two-color far self difference -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open SixVertexJams.Dyson
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4800000

private theorem scaled_sameBand_mean_bound {m : ℕ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    (x : Fin (m+1) → ℝ) (hx : StrictMono x) (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹) (k : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P) (hAP : A ≤ P) :
    ‖(8*Real.pi^3*I:ℂ)*((deformedDysonCountMean t x (dysonGraphEdge t x u₁ v₁):ℂ)-
      (deformedDysonCountMean t x (dysonGraphEdge t x u₂ v₂):ℂ))‖ ≤ 1048576*Real.log P := by
  let E := 24*(Real.log 768+6*Real.log (5*P))+314
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hMean := abs_deformedDysonCountMean_samePhaseBand_difference_le_commonCap ht hv₁ hv₂ ⟨x,hx⟩
    hMass₁ hMass₂ k hBand₁ hBand₂ hA hX hP1 hN hT hInv hAP
  change |deformedDysonCountMean t x (dysonGraphEdge t x u₁ v₁)-
    deformedDysonCountMean t x (dysonGraphEdge t x u₂ v₂)| ≤ 2*E at hMean
  have hLogLow : (1/2:ℝ) ≤ Real.log P := dyson_log_two_le_log_count (by linarith only [hP])
  have h768 : Real.log (768:ℝ) ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith only [hP])
  have h5 : Real.log (5:ℝ) ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith only [hP])
  have hE : E ≤ 1024*Real.log P := by
    dsimp only [E]
    rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) hP0.ne']
    linarith only [hLogLow,h768,h5]
  have hCoeff : ‖(8*Real.pi^3*I:ℂ)‖ ≤ 512 := by
    simp only [norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,norm_I,mul_one]
    have hCube := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 3
    norm_num at hCube
    linarith only [hCube]
  rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hMul := mul_le_mul hCoeff hMean (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 512)
  have hE' := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 1024)
  nlinarith only [hMul,hE']

theorem eventually_dyson_two_color_capped_far_self_difference_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : StrictMono x) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 8000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Differentiable ℝ S₁) (hSD₁ : Continuous (deriv S₁))
    (hS₂ : Differentiable ℝ S₂) (hSD₂ : Continuous (deriv S₂))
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
    (hLeft₂ : Tendsto (fun p => (S₂ p).re) atBot atBot)
    (hRight₁ : Tendsto (fun p => (S₁ p).re) atTop atTop)
    (hRight₂ : Tendsto (fun p => (S₂ p).re) atTop atTop) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ᶠ T : ℝ in atTop,
      ∀ (C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀ cL cR : ℝ,cL<u₁-4*r₁ → cL<u₂-4*r₂ → u₁+8*r₁<cR → u₂+8*r₂<cR →
      DysonCommonCappedResidueWindow x S₁ S₂ D₁.graph D₂.graph r₁ r₂ T P cL cR C₁ C₂ →
      ‖nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc
          (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₁ v₁) cR z-
            I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₂ v₂) cR z)+
        nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc
          (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₁ v₁) cR z-
            I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₂ v₂) cR z)‖ ≤ (10^35:ℝ)*(Real.log P)^5 := by
  intro r₁ r₂
  let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
  have hP' : 1000000 ≤ P := by linarith only [hP]
  have hr₁ : 0 < r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP] : 0 < P)).1
  have hr₂ : 0 < r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP] : 0 < P)).1
  have hGeo := dyson_straight_cross_core_source_geometry x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ k k
    hBand₁ hBand₂ hP' hInv hShift.le hCenters S₁ S₂ hS₁.continuous hS₂.continuous hZero₁ hZero₂
    hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂
  have hL := eventually_dyson_straight_cross_core_left_exterior_divided_difference_bound x ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k k hBand₁ hBand₂ hP hInv hShift.le hCenters S₁ S₂ hS₁.continuous hS₂ hSD₂
    hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hA hAP hX ha hb hLeft₂
  have hR := eventually_dyson_straight_cross_core_right_coupled_divided_difference_bound x ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k k hBand₁ hBand₂ hP hInv hShift.le hCenters S₁ S₂ hS₁ hSD₁ hS₂ hSD₂
    hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hA hAP hX ha hb hRight₁ hRight₂
  have hOpp := eventually_dyson_hybrid_capped_opposite_count_difference_norm_le_of_source x ht hv₁ hv₂
    hMass₁ hMass₂ k k hBand₁ hBand₂ hP' hN hT hInv hA hAP hX ha hb hShift D₁ D₂ S₁ S₂
    hS₁ hSD₁ hZero₁ hUpper₁ hPhase₁ hS₂ hSD₂ hZero₂ hUpper₂ hPhase₂
  have hNeg := hLeft₂.comp tendsto_neg_atTop_atBot
  filter_upwards [hL,hR,hOpp,hNeg.eventually (eventually_lt_atBot (-A-1)),
    hRight₁.eventually (eventually_gt_atTop (A+1))] with T hL hR hOpp hRemoteL hRemoteR
  intro C₁ C₂ cL cR hcL₁ hcL₂ hcR₁ hcR₂ W
  change (S₂ (-T)).re< -A-1 at hRemoteL
  let ΔQ := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₁ v₁) cR z-
    I*dysonVerticalCountKernel x t (dysonGraphEdge t x u₂ v₂) cR z
  let M := (8*Real.pi^3*I:ℂ)*((deformedDysonCountMean t x (dysonGraphEdge t x u₁ v₁):ℂ)-
    (deformedDysonCountMean t x (dysonGraphEdge t x u₂ v₂):ℂ))
  have hOL : -T-1 ≤ -r₂ := by linarith only [C₂.order]
  have hOR : r₁ ≤ T+1 := by linarith only [C₁.order]
  have hKMeta (z : ℂ) (hz : z ∈ K.path '' Icc (0:ℝ) 1) : (∀ i,z ≠ (x i:ℂ)) ∧ z.re<cR := by
    obtain ⟨q,hq,rfl⟩ := hz
    refine ⟨?_,?_⟩
    · intro i he
      exact (hGeo.1 q hq).1.ne' (by rw [he];exact Complex.ofReal_im _)
    · have hD := (hGeo.1 q hq).2.2
      have hRe := Complex.re_le_norm (K.path q-stieltjesSpectralPoint u₂ v₂)
      simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hRe
      change ‖K.path q-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*r₂ at hD
      linarith only [hD,hRe,hcR₂,hr₂]
  have hLMeta (z : ℂ) (hz : z ∈ C₂.leftArc.path '' Icc (-T-1) (-r₂)) :
      (∀ i,z ≠ (x i:ℂ)) ∧ z.re<cR := by
    obtain ⟨q,hq,rfl⟩ := hz
    exact ⟨W.nodes₂ true q hq,(W.far₂ true q hq).2⟩
  have hRMeta (z : ℂ) (hz : z ∈ C₁.rightArc.path '' Icc r₁ (T+1)) :
      (∀ i,z ≠ (x i:ℂ)) ∧ z.re<cR := by
    obtain ⟨q,hq,rfl⟩ := hz
    exact ⟨W.nodes₁ false q hq,(W.far₁ false q hq).2⟩
  have hKL : ‖nativeReflectedDividedDifferencePair K C₂.leftArc ΔQ‖ ≤ 2*(10^33:ℝ)*(Real.log P)^5 := by
    rw [dyson_exterior_count_pair_sub x ht _ _ cR (by norm_num) hOL K C₂.leftArc hKMeta hLMeta]
    have hLa := hL C₁ C₂ cR (by linarith only [hcR₁,hr₁]) (by linarith only [hcR₂,hr₂])
      (fun q hq => (W.far₂ true q hq).2) (dysonGraphEdge t x u₁ v₁) (Or.inl rfl)
    have hLb := hL C₁ C₂ cR (by linarith only [hcR₁,hr₁]) (by linarith only [hcR₂,hr₂])
      (fun q hq => (W.far₂ true q hq).2) (dysonGraphEdge t x u₂ v₂) (Or.inr rfl)
    exact (norm_sub_le _ _).trans (by linarith only [hLa,hLb])
  have hKR : ‖nativeReflectedDividedDifferencePair K C₁.rightArc ΔQ‖ ≤ 2*(10^33:ℝ)*(Real.log P)^5 := by
    rw [dyson_exterior_count_pair_sub_coupled x ht _ _ cR (by norm_num) hOR K C₁.rightArc hKMeta hRMeta]
    have hRa := hR C₁ C₂ cL cR hcL₁ hcL₂ (by linarith only [hcR₁,hr₁]) (by linarith only [hcR₂,hr₂])
      (fun q hq => W.far₁ false q hq) (dysonGraphEdge t x u₁ v₁) (Or.inl rfl)
    have hRb := hR C₁ C₂ cL cR hcL₁ hcL₂ (by linarith only [hcR₁,hr₁]) (by linarith only [hcR₂,hr₂])
      (fun q hq => W.far₁ false q hq) (dysonGraphEdge t x u₂ v₂) (Or.inr rfl)
    exact (norm_sub_le _ _).trans (by linarith only [hRa,hRb])
  have hKK := dyson_straight_cross_core_exterior_difference_self_bound x ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k k hBand₁ hBand₂ (by linarith only [hP]) hInv hShift.le hCenters
    S₁ S₂ hS₁.continuous hS₂.continuous hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hcR₁ hcR₂
  have hLR := hOpp cL cR C₁ C₂ W
  have hLK := dyson_exterior_count_difference_pair_swap x ht (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR hOL (by norm_num) C₂.leftArc K hLMeta hKMeta
  have hRL := dyson_exterior_count_difference_pair_swap x ht (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR hOR hOL C₁.rightArc C₂.leftArc hRMeta hLMeta
  have hRK := dyson_exterior_count_difference_pair_swap x ht (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) cR hOR (by norm_num) C₁.rightArc K hRMeta hKMeta
  have hCurrent := dyson_exterior_count_three_current_difference_eq_countMean_difference x hx ht
    (by linarith only [hP,hA] : 0 < A+1) (by linarith only [W.right,hAP,hP] : A+1<cR)
    (fun i => lt_of_le_of_lt (hX i) (lt_add_one A)) (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
    hOL (by norm_num) hOR C₂.leftArc K C₁.rightArc C₂.left_start
    (by simp only [K,straightDysonContourArc_start,C₂.left_end])
    (by simp only [K,straightDysonContourArc_end,C₁.right_start]) C₁.right_end
    (fun q hq => (C₂.left_data q hq).1) (fun q hq => (hGeo.1 q hq).1.le)
    (fun q hq => (C₁.right_data q hq).1)
    (by intro i; rintro ⟨q,hq,he⟩;exact (hLMeta _ ⟨q,hq,rfl⟩).1 i he)
    (by intro i; rintro ⟨q,hq,he⟩;exact (hKMeta _ ⟨q,hq,rfl⟩).1 i he)
    (by intro i; rintro ⟨q,hq,he⟩;exact (hRMeta _ ⟨q,hq,rfl⟩).1 i he)
    (fun z hz => (hLMeta z hz).2) (fun z hz => (hKMeta z hz).2) (fun z hz => (hRMeta z hz).2)
    (by
      intro i
      have hLo := (abs_le.mp (hX i)).1
      have hHi := (abs_le.mp (hX i)).2
      exact ⟨by linarith only [hRemoteL,hLo],by linarith only [hRemoteR,hHi]⟩)
  change nativeThreeReflectedDividedDifferenceSelfCurrent C₂.leftArc K C₁.rightArc ΔQ=M at hCurrent
  change nativeReflectedDividedDifferencePair C₂.leftArc K ΔQ=nativeReflectedDividedDifferencePair K C₂.leftArc ΔQ at hLK
  change nativeReflectedDividedDifferencePair C₁.rightArc C₂.leftArc ΔQ=nativeReflectedDividedDifferencePair C₂.leftArc C₁.rightArc ΔQ at hRL
  change nativeReflectedDividedDifferencePair C₁.rightArc K ΔQ=nativeReflectedDividedDifferencePair K C₁.rightArc ΔQ at hRK
  unfold nativeThreeReflectedDividedDifferenceSelfCurrent at hCurrent
  rw [hLK,hRL,hRK] at hCurrent
  have hExact : nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc ΔQ+
      nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc ΔQ=
      M-nativeReflectedDividedDifferencePair K K ΔQ-2*nativeReflectedDividedDifferencePair C₂.leftArc C₁.rightArc ΔQ-
        2*nativeReflectedDividedDifferencePair K C₂.leftArc ΔQ-2*nativeReflectedDividedDifferencePair K C₁.rightArc ΔQ := by
    linear_combination hCurrent
  have hM := scaled_sameBand_mean_bound x hx ht hv₁ hv₂ hMass₁ hMass₂ k hBand₁ hBand₂ hP' hA hX hN hT hInv hAP
  rw [hExact]
  have h₁ := norm_sub_le M (nativeReflectedDividedDifferencePair K K ΔQ)
  have h₂ := norm_sub_le (M-nativeReflectedDividedDifferencePair K K ΔQ)
    (2*nativeReflectedDividedDifferencePair C₂.leftArc C₁.rightArc ΔQ)
  have h₃ := norm_sub_le (M-nativeReflectedDividedDifferencePair K K ΔQ-2*nativeReflectedDividedDifferencePair C₂.leftArc C₁.rightArc ΔQ)
    (2*nativeReflectedDividedDifferencePair K C₂.leftArc ΔQ)
  have h₄ := norm_sub_le (M-nativeReflectedDividedDifferencePair K K ΔQ-2*nativeReflectedDividedDifferencePair C₂.leftArc C₁.rightArc ΔQ-
    2*nativeReflectedDividedDifferencePair K C₂.leftArc ΔQ) (2*nativeReflectedDividedDifferencePair K C₁.rightArc ΔQ)
  simp only [norm_mul,Complex.norm_ofNat] at h₂ h₃ h₄
  have hP0 : 0 < P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hPow5 : (1:ℝ) ≤ (Real.log P)^5 := one_le_pow₀ hLog
  have hPow1 : Real.log P ≤ (Real.log P)^5 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hLog : (1:ℝ)≤(Real.log P)^4) (by linarith only [hLog] : 0 ≤ Real.log P)
    convert h using 1 <;> ring
  nlinarith only [h₁,h₂,h₃,h₄,hM,hKK,hLR,hKL,hKR,hPow5,hPow1]

end
end AggarwalHuang
