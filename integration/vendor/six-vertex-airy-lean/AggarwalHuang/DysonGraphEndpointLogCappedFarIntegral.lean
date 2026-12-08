import AggarwalHuang.DysonGraphEndpointLogNativeFarIntegral
import AggarwalHuang.DysonGraphCountNativeFarIntegral
import AggarwalHuang.DysonCappedFarKernelMass
import AggarwalHuang.DysonGraphBareCapL1Limit
import AggarwalHuang.ComplexLogReverseNormIntegral

/-! # Actual source endpoint-log budgets on the actual real-capped far arms -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem dyson_descentGraph_endpointLog_capped_far_natural_and_bare_of_source_data {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)

    (Ga : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)

    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (left : Bool) (z₀ : ℂ)
    (hData : DysonAscentEndpointLogData P
      (radialFarArmPhaseBranch S hDiff.continuous ‖dysonSaddleHessian x u₂ v₂‖ left) z₀)
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (e j : Bool) :
    let R := dysonResidueRadialCutoff x u₂ v₂ P
    let H := dysonGraphCountIntegrand x t E Ga.graph
    ∀ᶠ T : ℝ in atTop,∀ (G₁ G₂ : VerticalGraph),∀ C : DysonRealCappedFarArcPair S G₁ G₂ R T,
      (IntervalIntegrable (cappedFarSignedKernel C left e (fun z => H z*Complex.log (z-dysonConjugateIf j z₀)))
        volume (if left then -T-1 else R) (if left then -R else T+1) ∧
       (∫ q in (if left then -T-1 else R)..(if left then -R else T+1),
         ‖cappedFarSignedKernel C left e (fun z => H z*Complex.log (z-dysonConjugateIf j z₀)) q‖) ≤
           (12*10^29:ℝ)*(Real.log P)^5+1/100) ∧
      (IntervalIntegrable (cappedFarSignedKernel C left e H)
        volume (if left then -T-1 else R) (if left then -R else T+1) ∧
       (∫ q in (if left then -T-1 else R)..(if left then -R else T+1),
         ‖cappedFarSignedKernel C left e H q‖) ≤ (8*10^25:ℝ)*(Real.log P)^4+1/100) := by
  intro R H
  have hNatRadial := dyson_descentGraph_endpointLog_native_far_integrable_of_source_data x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga S hDiff hZero hUpper hPhase left z₀ hData E hE e j
  have hB := dyson_descentGraph_count_native_far_integrable_of_source x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga S hDiff hZero hUpper hPhase left E hE e
  have hCapN := dyson_radial_graph_endpointLog_caps_l1_tendsto_zero x ht hv₂ E A hX Ga.graph
    Ga.bounded_re Ga.velocity_measurable Ga.velocity_bound S hDiff.continuous hUpper hPhase z₀ left e j
  have hCapB := dyson_radial_graph_bare_caps_l1_tendsto_zero x ht hv₂ E A hX Ga.graph
    Ga.bounded_re Ga.velocity_measurable Ga.velocity_bound S hDiff.continuous hUpper hPhase left e
  filter_upwards [eventually_gt_atTop R,hCapN.1,hCapB.1,
    hCapN.2.1.eventually_le_const (by norm_num : (0:ℝ)<1/100),
    hCapB.2.1.eventually_le_const (by norm_num : (0:ℝ)<1/100)] with T hRT hNI hBI hNM hBM
  intro G₁ G₂ C
  have hNat := C.integrable_mass_le_radial_add_cap (B:=(12*10^29:ℝ)*(Real.log P)^5) (M:=(1/100:ℝ)) S hDiff hVel hRT hUpper left e
    (fun z => H z*Complex.log (z-dysonConjugateIf j z₀))
    (hNatRadial.1.congr (ae_of_all _ fun q => by dsimp only [radialFarEndpointLogNativeKernel,H];ring))
    (by simpa only [H,radialFarEndpointLogNativeKernel,mul_assoc] using hNatRadial.2)
    (hNI.2.congr (fun q _ => by dsimp only [dysonGraphEndpointLogCapKernel,H];ring))
    (by
      simpa only [intervalIntegral.integral_of_le (hUpper _).le,←integral_Icc_eq_integral_Ioc,
        dysonGraphEndpointLogCapKernel,H,mul_assoc] using hNM)
  have hBare := C.integrable_mass_le_radial_add_cap (B:=(8*10^25:ℝ)*(Real.log P)^4) (M:=(1/100:ℝ)) S hDiff hVel hRT hUpper left e H
    (by simpa only [radialGraphCountKernel,radialFarCountNativeKernel,H,R] using! hB.1)
    (by simpa only [radialGraphCountKernel,radialFarCountNativeKernel,H] using hB.2)
    (by simpa only [dysonGraphBareCapKernel,H] using! hBI.2)
    (by
      simpa only [intervalIntegral.integral_of_le (hUpper _).le,←integral_Icc_eq_integral_Ioc,
        dysonGraphBareCapKernel,H] using hBM)
  exact ⟨hNat,hBare⟩

def cappedFarEndpointLogNativeKernel {S : ℝ → ℂ} {G₁ G₂ : VerticalGraph} {R T : ℝ}
    (C : DysonRealCappedFarArcPair S G₁ G₂ R T) (H : ℂ → ℂ) (z₀ : ℂ)
    (left e j reverse : Bool) (q : ℝ) : ℂ :=
  cappedFarSignedKernel C left e (fun z => H z*Complex.log
    (if reverse then dysonConjugateIf j z₀-z else z-dysonConjugateIf j z₀)) q

theorem dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)

    (Ga : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)

    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (left : Bool) (z₀ : ℂ)
    (hData : DysonAscentEndpointLogData P
      (radialFarArmPhaseBranch S hDiff.continuous ‖dysonSaddleHessian x u₂ v₂‖ left) z₀)
    (E : ℝ) (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (e j : Bool) (reverse : Bool) :
    let R := dysonResidueRadialCutoff x u₂ v₂ P
    let H := dysonGraphCountIntegrand x t E Ga.graph
    ∀ᶠ T : ℝ in atTop,∀ (G₁ G₂ : VerticalGraph),∀ C : DysonRealCappedFarArcPair S G₁ G₂ R T,
      IntervalIntegrable (cappedFarEndpointLogNativeKernel C H z₀ left e j reverse)
        volume (if left then -T-1 else R) (if left then -R else T+1) ∧
      (∫ q in (if left then -T-1 else R)..(if left then -R else T+1),
        ‖cappedFarEndpointLogNativeKernel C H z₀ left e j reverse q‖) ≤
          (10^31:ℝ)*(Real.log P)^5+1 := by
  intro R H
  have hSource := dyson_descentGraph_endpointLog_capped_far_natural_and_bare_of_source_data x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga S hDiff hVel hZero
    hUpper hPhase left z₀ hData E hE e j
  have hP0 : 0 < P := by linarith only [hP]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hPow : (Real.log P)^4 ≤ (Real.log P)^5 := by
    calc
      _ = (Real.log P)^4*1 := (mul_one _).symm
      _ ≤ (Real.log P)^4*Real.log P := mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = _ := (pow_succ _ 4).symm
  filter_upwards [hSource,eventually_gt_atTop R] with T hSource hRT
  intro G₁ G₂ C
  obtain ⟨hNat,hBare⟩ := hSource G₁ G₂ C
  have hab : (if left then -T-1 else R) ≤ (if left then -R else T+1) := by
    cases left <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith only [hRT]
  cases reverse
  · refine ⟨hNat.1,?_⟩
    exact hNat.2.trans (by dsimp only [H] at *;nlinarith [show (0:ℝ) ≤ (Real.log P)^5 by positivity])
  · let U := C.selectArc left
    let V := cappedFarSignedKernel C left e H
    let Path := fun q => dysonConjugateIf e (U.path q)
    have hPath : ContinuousOn Path (Icc (if left then -T-1 else R) (if left then -R else T+1)) :=
      (continuous_dysonConjugateIf e).continuousOn.comp U.continuousOn_path (mapsTo_univ _ _)
    have hNatural : IntervalIntegrable (fun q => V q*Complex.log (Path q-dysonConjugateIf j z₀))
        volume (if left then -T-1 else R) (if left then -R else T+1) :=
      hNat.1.congr (fun q _ => by dsimp only [V,Path,U,cappedFarSignedKernel];ring)
    have hRev := intervalIntegrable_reverse_log_and_mass_le hab V Path hPath (dysonConjugateIf j z₀) hBare.1 hNatural
    have hI : IntervalIntegrable (cappedFarEndpointLogNativeKernel C H z₀ left e j true)
        volume (if left then -T-1 else R) (if left then -R else T+1) :=
      hRev.1.congr (fun q _ => by simp only [V,Path,U,cappedFarSignedKernel,cappedFarEndpointLogNativeKernel,↓reduceIte,mul_assoc])
    refine ⟨hI,?_⟩
    have hEqNatural : (fun q => ‖V q*Complex.log (Path q-dysonConjugateIf j z₀)‖)=
        (fun q => ‖cappedFarSignedKernel C left e (fun z => H z*Complex.log (z-dysonConjugateIf j z₀)) q‖) := by
      funext q
      dsimp only [V,Path,U,cappedFarSignedKernel]
      rw [mul_assoc]
    have hEqRev : (fun q => ‖V q*Complex.log (dysonConjugateIf j z₀-Path q)‖)=
        (fun q => ‖cappedFarEndpointLogNativeKernel C H z₀ left e j true q‖) := by
      funext q
      simp only [V,Path,U,cappedFarSignedKernel,cappedFarEndpointLogNativeKernel,↓reduceIte,mul_assoc]
    rw [hEqRev,hEqNatural] at hRev
    have hMass0 : 0 ≤ (8*10^25:ℝ)*(Real.log P)^4+1/100 := by positivity
    have hB := mul_le_mul_of_nonneg_left hBare.2 Real.pi_pos.le
    have hPi := mul_le_mul_of_nonneg_right Real.pi_le_four hMass0
    apply hRev.2.trans
    have hH := add_le_add hNat.2 (hB.trans hPi)
    apply hH.trans
    nlinarith only [hPow,show (0:ℝ) ≤ (Real.log P)^5 by positivity]

theorem dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)

    (Ga : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)

    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (z₀ : ℂ)
    (hData : ∀ left : Bool,DysonAscentEndpointLogData P
      (radialFarArmPhaseBranch S hDiff.continuous ‖dysonSaddleHessian x u₂ v₂‖ left) z₀) :
    let R := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ᶠ T : ℝ in atTop,∀ (G₁ G₂ : VerticalGraph),∀ C : DysonRealCappedFarArcPair S G₁ G₂ R T,
      ∀ left e j reverse : Bool,∀ E : ℝ,
        E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ →
      IntervalIntegrable (cappedFarEndpointLogNativeKernel C (dysonGraphCountIntegrand x t E Ga.graph)
        z₀ left e j reverse) volume (if left then -T-1 else R) (if left then -R else T+1) ∧
      (∫ q in (if left then -T-1 else R)..(if left then -R else T+1),
        ‖cappedFarEndpointLogNativeKernel C (dysonGraphCountIntegrand x t E Ga.graph) z₀ left e j reverse q‖) ≤
          (10^31:ℝ)*(Real.log P)^5+1 := by
  intro R
  have hFixed (colour left e j reverse : Bool) :=
    dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed x ht hv₁ hv₂
      hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga S hDiff hVel hZero
      hUpper hPhase left z₀ (hData left)
      (if colour then dysonGraphEdge t x u₁ v₁ else dysonGraphEdge t x u₂ v₂)
      (by cases colour;exact Or.inr rfl;exact Or.inl rfl) e j reverse
  have hAll := Filter.eventually_all.mpr fun colour : Bool => Filter.eventually_all.mpr fun left : Bool =>
    Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun j : Bool =>
      Filter.eventually_all.mpr fun reverse : Bool => hFixed colour left e j reverse
  filter_upwards [hAll] with T hAll
  intro G₁ G₂ C left e j reverse E hE
  rcases hE with rfl|rfl
  · exact hAll true left e j reverse G₁ G₂ C
  · exact hAll false left e j reverse G₁ G₂ C

theorem dyson_descentGraph_count_capped_far_integrable_of_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)

    (Ga : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)

    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ)) (left : Bool) (E : ℝ)
    (hE : E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂) (e : Bool) :
    let R := dysonResidueRadialCutoff x u₂ v₂ P
    let H := dysonGraphCountIntegrand x t E Ga.graph
    ∀ᶠ T : ℝ in atTop,∀ (G₁ G₂ : VerticalGraph),∀ C : DysonRealCappedFarArcPair S G₁ G₂ R T,
      IntervalIntegrable (cappedFarSignedKernel C left e H)
        volume (if left then -T-1 else R) (if left then -R else T+1) ∧
      (∫ q in (if left then -T-1 else R)..(if left then -R else T+1),
        ‖cappedFarSignedKernel C left e H q‖) ≤ (8*10^25:ℝ)*(Real.log P)^4+1 := by
  intro R H
  have hB := dyson_descentGraph_count_native_far_integrable_of_source x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift Ga S hDiff hZero hUpper hPhase left E hE e
  have hCapB := dyson_radial_graph_bare_caps_l1_tendsto_zero x ht hv₂ E A hX Ga.graph
    Ga.bounded_re Ga.velocity_measurable Ga.velocity_bound S hDiff.continuous hUpper hPhase left e
  filter_upwards [eventually_gt_atTop R,hCapB.1,
    hCapB.2.1.eventually_le_const (by norm_num : (0:ℝ)<1)] with T hRT hBI hBM
  intro G₁ G₂ C
  exact C.integrable_mass_le_radial_add_cap (B:=(8*10^25:ℝ)*(Real.log P)^4) (M:=(1:ℝ))
    S hDiff hVel hRT hUpper left e H
    (by simpa only [radialGraphCountKernel,radialFarCountNativeKernel,H,R] using! hB.1)
    (by simpa only [radialGraphCountKernel,radialFarCountNativeKernel,H] using hB.2)
    (by simpa only [dysonGraphBareCapKernel,H] using! hBI.2)
    (by simpa only [intervalIntegral.integral_of_le (hUpper _).le,←integral_Icc_eq_integral_Ioc,
      dysonGraphBareCapKernel,H] using hBM)

end
end AggarwalHuang
