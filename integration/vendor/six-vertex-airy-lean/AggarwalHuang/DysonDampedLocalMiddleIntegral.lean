import AggarwalHuang.DysonDampedLocalSourceMetadata
import AggarwalHuang.DysonExponentialCutTwoColorSplit
import AggarwalHuang.DysonMixedGaInnerEndpointLogIntegral
import AggarwalHuang.DysonColoredEndpointLogWholeDescent
import AggarwalHuang.DysonBareGaussianPairWholeDescent
import AggarwalHuang.DysonDampedSignedKernel
import AggarwalHuang.DysonSeparatedKernelIntegrability

/-! # The actual damped local-middle kernel is controlled by its two original Gaussian colors -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3200000

private theorem norm_complexLog_ge_abs_log_norm (z : ℂ) :
    |Real.log ‖z‖| ≤ ‖Complex.log z‖ := by
  simpa only [Complex.log_re] using Complex.abs_re_le_norm (Complex.log z)

theorem norm_dysonDampedSignedGraphResiduePhaseKernel_le_two_color_logs
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ z₀ : ℂ) (e f : Bool) (p : ℝ×ℝ)
    (hw : 0 < (positiveCurveExtension W s₁ p.1).im)
    (hv : 0 < (positiveCurveExtension Z s₂ p.2).im) (hδ : 0 < (a-b)/t)
    (hOffW : ∀ j : Bool,dysonConjugateIf e (positiveCurveExtension W s₁ p.1) ≠ dysonConjugateIf j z₀)
    (hOffV : ∀ j : Bool,dysonConjugateIf f (positiveCurveExtension Z s₂ p.2) ≠ dysonConjugateIf j z₀)
    (hSmallW : ∀ j : Bool,‖((((a-b)/t:ℝ):ℂ))*(dysonConjugateIf e (positiveCurveExtension W s₁ p.1)-dysonConjugateIf j z₀)‖ ≤ 1)
    (hSmallV : ∀ j : Bool,‖((((a-b)/t:ℝ):ℂ))*(dysonConjugateIf f (positiveCurveExtension Z s₂ p.2)-dysonConjugateIf j z₀)‖ ≤ 1) :
    let Ka := dysonColoredGaussianPairPhaseKernel x t a b a W Z s₁ s₂ e f p
    let Kb := dysonColoredGaussianPairPhaseKernel x t a b b W Z s₁ s₂ e f p
    ‖dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ e f p‖ ≤
      (2*|Real.log ((a-b)/t)|+2*Real.pi+4)*(‖Ka‖+‖Kb‖)+
        ‖dysonGaussianPairInnerEndpointLogKernel x t a b b W Z s₁ s₂ z₀ e f false p‖+
        ‖dysonGaussianPairInnerEndpointLogKernel x t a b b W Z s₁ s₂ z₀ e f true p‖+
        ‖dysonColoredEndpointLogPhaseKernel x t a b a W Z s₁ s₂ z₀ e f false p‖+
        ‖dysonColoredEndpointLogPhaseKernel x t a b a W Z s₁ s₂ z₀ e f true p‖ := by
  intro Ka Kb
  let w := positiveCurveExtension W s₁ p.1
  let v := positiveCurveExtension Z s₂ p.2
  let sw := dysonConjugateIf e w
  let sv := dysonConjugateIf f v
  let dW := dysonConjugateIf e (-(deriv (finiteDysonPhase t a x) w)⁻¹)
  let dZ := dysonConjugateIf f ((deriv (finiteDysonPhase t b x) v)⁻¹)
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let δ := (a-b)/t
  have hwN : ∀ i,sw ≠ (x i:ℂ) := fun i => dysonConjugateIf_ne_real_of_upper hw e (x i)
  have hvN : ∀ i,sv ≠ (x i:ℂ) := fun i => dysonConjugateIf_ne_real_of_upper hv f (x i)
  have hRatio := exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a b hwN hvN
  have hExp : Complex.exp (finiteDysonPhase t a x sw-finiteDysonPhase t b x sv-((δ*(a+b)/2:ℝ):ℂ))=
      Fa sw/Fb sv*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ)) := by
    rw [show finiteDysonPhase t a x sw-finiteDysonPhase t b x sv-((δ*(a+b)/2:ℝ):ℂ)=
      (finiteDysonPhase t a x sw-finiteDysonPhase t b x sv)+(-((δ*(a+b)/2:ℝ):ℂ)) by ring,
      Complex.exp_add,hRatio]
    rfl
  have hKa : dW*dZ*(Fa sw/Fa sv)/(sw-sv)^2= -Ka := by
    dsimp only [dW,dZ,Fa,sw,sv,w,v,Ka,dysonColoredGaussianPairPhaseKernel]
    cases e <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,map_neg] <;> ring
  have hKb : dW*dZ*(Fb sw/Fb sv)/(sw-sv)^2= -Kb := by
    dsimp only [dW,dZ,Fb,sw,sv,w,v,Kb,dysonColoredGaussianPairPhaseKernel]
    cases e <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,map_neg] <;> ring
  have hPoint := norm_dyson_normalized_exponential_cut_le_two_color_endpoint_logs x ht a b hwN hvN hδ dW dZ
    (hOffW false) (hOffW true) (hOffV false) (hOffV true)
    (hSmallW false) (hSmallW true) (hSmallV false) (hSmallV true)
  change ‖dW*dZ*(Fa sw/Fb sv*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ)))*exponentialArmLogCut δ sw sv z₀/(sw-sv)^2‖ ≤ _ at hPoint
  dsimp only at hPoint
  change ‖dW*dZ*(Fa sw/Fb sv*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ)))*exponentialArmLogCut δ sw sv z₀/(sw-sv)^2‖ ≤
    ‖dW*dZ*(Fb sw/Fb sv)/(sw-sv)^2‖*(2*|Real.log δ|+|Real.log ‖sw-z₀‖|+|Real.log ‖sw-conj z₀‖|+2*Real.pi+4)+
    ‖dW*dZ*(Fa sw/Fa sv)/(sw-sv)^2‖*(2*|Real.log δ|+|Real.log ‖sv-z₀‖|+|Real.log ‖sv-conj z₀‖|+2*Real.pi+4) at hPoint
  rw [hKb,hKa,norm_neg,norm_neg] at hPoint
  have hNorm : ‖dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ e f p‖=
      ‖dW*dZ*(Fa sw/Fb sv*Complex.exp (-((δ*(a+b)/2:ℝ):ℂ)))*exponentialArmLogCut δ sw sv z₀/(sw-sv)^2‖ := by
    dsimp only [dysonDampedSignedGraphResiduePhaseKernel,dysonDampedSignedGraphResiduePointKernel]
    rw [hExp]
  have hIW (j : Bool) : ‖Kb‖*|Real.log ‖sw-dysonConjugateIf j z₀‖| ≤
      ‖dysonGaussianPairInnerEndpointLogKernel x t a b b W Z s₁ s₂ z₀ e f j p‖ := by
    change _ ≤ ‖Kb*Complex.log (sw-dysonConjugateIf j z₀)‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_complexLog_ge_abs_log_norm _) (norm_nonneg _)
  have hOV (j : Bool) : ‖Ka‖*|Real.log ‖sv-dysonConjugateIf j z₀‖| ≤
      ‖dysonColoredEndpointLogPhaseKernel x t a b a W Z s₁ s₂ z₀ e f j p‖ := by
    change _ ≤ ‖Ka*Complex.log (sv-dysonConjugateIf j z₀)‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_complexLog_ge_abs_log_norm _) (norm_nonneg _)
  rw [hNorm]
  exact hPoint.trans (by
    have hW₀ := hIW false
    have hW₁ := hIW true
    have hV₀ := hOV false
    have hV₁ := hOV true
    simp only [dysonConjugateIf,Bool.false_eq_true,↓reduceIte] at hW₀ hW₁ hV₀ hV₁
    dsimp only [δ]
    nlinarith only [hW₀,hW₁,hV₀,hV₁])

private theorem signed_endpoint_ne_of_upper {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (h : w ≠ z) (e j : Bool) : dysonConjugateIf e w ≠ dysonConjugateIf j z := by
  intro he
  have hD := norm_sub_le_signed_sub_of_upper hw hz e j
  rw [he,sub_self,norm_zero] at hD
  exact (norm_pos_iff.mpr (sub_ne_zero.mpr h)).not_ge hD

private theorem integral_norm_le_damped_log_majorant {μ : Measure (ℝ×ℝ)}
    (F Ka Kb I₀ I₁ O₀ O₁ : ℝ×ℝ → ℂ) {C BK BI BO : ℝ} (hC : 0 ≤ C)
    (hKa : Integrable Ka μ) (hKb : Integrable Kb μ) (hI₀ : Integrable I₀ μ) (hI₁ : Integrable I₁ μ)
    (hO₀ : Integrable O₀ μ) (hO₁ : Integrable O₁ μ) (hFM : AEStronglyMeasurable F μ)
    (hKaB : (∫ p,‖Ka p‖ ∂μ) ≤ BK) (hKbB : (∫ p,‖Kb p‖ ∂μ) ≤ BK)
    (hI₀B : (∫ p,‖I₀ p‖ ∂μ) ≤ BI) (hI₁B : (∫ p,‖I₁ p‖ ∂μ) ≤ BI)
    (hO₀B : (∫ p,‖O₀ p‖ ∂μ) ≤ BO) (hO₁B : (∫ p,‖O₁ p‖ ∂μ) ≤ BO)
    (hDom : ∀ᵐ p ∂μ,‖F p‖ ≤ C*(‖Ka p‖+‖Kb p‖)+‖I₀ p‖+‖I₁ p‖+‖O₀ p‖+‖O₁ p‖) :
    Integrable F μ ∧ (∫ p,‖F p‖ ∂μ) ≤ C*(2*BK)+2*BI+2*BO := by
  have hA := (hKa.norm.add hKb.norm).const_mul C
  have hB := hA.add hI₀.norm
  have hD := hB.add hI₁.norm
  have hE := hD.add hO₀.norm
  have hAll := hE.add hO₁.norm
  have hFI : Integrable F μ := hAll.mono' hFM hDom
  have hMass := integral_mono_ae hFI.norm hAll hDom
  simp only [Pi.add_apply] at hMass
  rw [integral_add (f:=fun p => C*(‖Ka p‖+‖Kb p‖)+‖I₀ p‖+‖I₁ p‖+‖O₀ p‖) (g:=fun p => ‖O₁ p‖) hE hO₁.norm,
    integral_add (f:=fun p => C*(‖Ka p‖+‖Kb p‖)+‖I₀ p‖+‖I₁ p‖) (g:=fun p => ‖O₀ p‖) hD hO₀.norm,
    integral_add (f:=fun p => C*(‖Ka p‖+‖Kb p‖)+‖I₀ p‖) (g:=fun p => ‖I₁ p‖) hB hI₁.norm,
    integral_add (f:=fun p => C*(‖Ka p‖+‖Kb p‖)) (g:=fun p => ‖I₀ p‖) hA hI₀.norm,
    integral_const_mul,integral_add hKa.norm hKb.norm] at hMass
  have hScalar := mul_le_mul_of_nonneg_left (add_le_add hKaB hKbB) hC
  exact ⟨hFI,hMass.trans (by linarith only [hScalar,hI₀B,hI₁B,hO₀B,hO₁B])⟩


theorem dyson_damped_signed_graph_residue_local_middle_integrable_bound {m : ℕ}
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
    (hab : dysonGraphEdge t x u₂ v₂ < dysonGraphEdge t x u₁ v₁)
    (hShiftEq : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))

    (z₀ : ℂ) (hz₀ : 0 < z₀.im)
    (hEndpointPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x z₀=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ)) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    let ε := (P^2)⁻¹
    let T := Ioo 0 (100*ε) ×ˢ Ioc ε (100*ε)
    ∀ e f : Bool,
      IntegrableOn (dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ e f)
        T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ e f p‖
        ∂((volume : Measure ℝ).prod volume)) ≤ (10^31:ℝ)*(Real.log P)^5 := by
  intro a b s₁ s₂ ε T e f
  let μ := ((volume : Measure ℝ).prod volume).restrict T
  let S := Ioi (0:ℝ) ×ˢ Ioi ε
  let F := dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ e f
  let Ka := dysonColoredGaussianPairPhaseKernel x t a b a W Z s₁ s₂ e f
  let Kb := dysonColoredGaussianPairPhaseKernel x t a b b W Z s₁ s₂ e f
  let In := dysonGaussianPairInnerEndpointLogKernel x t a b b W Z s₁ s₂ z₀ e f
  let Out := dysonColoredEndpointLogPhaseKernel x t a b a W Z s₁ s₂ z₀ e f
  let C := 2*|Real.log ((a-b)/t)|+2*Real.pi+4
  let c := (finiteDysonPhase t b x z₀-finiteDysonPhase t b x s₂).re
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr
    (by linarith only [hP,Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := zero_le_one.trans hLog
  have hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := hShiftEq.le
  have hδ : 0 < (a-b)/t := div_pos (sub_pos.mpr hab) ht
  have hC0 : 0 ≤ C := by dsimp only [C];positivity
  have hCUpper : C ≤ 64*Real.log P := by
    have hh := abs_log_observation_slope_le_commonCap ht hP2 hT hInv hab hShiftEq
    dsimp only [C]
    linarith only [hh,hLog,Real.pi_lt_four]
  have hSub : T ⊆ S := fun p hp => ⟨hp.1.1,hp.2.1⟩
  have hRestrict (K : ℝ×ℝ → ℂ) (B : ℝ)
      (hI : IntegrableOn K S (volume.prod volume))
      (hB : (∫ p in S,‖K p‖ ∂volume.prod volume) ≤ B) :
      Integrable K μ ∧ (∫ p,‖K p‖ ∂μ) ≤ B :=
    ⟨hI.mono_set hSub,(setIntegral_mono_set hI.norm (ae_of_all _ fun p => norm_nonneg (K p)) (ae_of_all _ fun _ hmem => hSub hmem)).trans hB⟩
  have hBare := dyson_colored_gaussian_pair_whole_descent_far_ascent_integrable_of_source x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint
  have hInner := dyson_mixed_colored_gaussian_pair_inner_own_endpoint_log_integrable_bound x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint z₀ hz₀ hEndpointPhase b (Or.inr rfl)
  have hOuter := dyson_colored_endpointLog_whole_descent_far_ascent_integrable_of_source_endpoint x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift
    W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint hz₀ hEndpointPhase a (Or.inl rfl)
  have hKa := hRestrict Ka _ (hBare a (Or.inl rfl) e f).1 (hBare a (Or.inl rfl) e f).2
  have hKb := hRestrict Kb _ (hBare b (Or.inr rfl) e f).1 (hBare b (Or.inr rfl) e f).2
  have hI₀ := hRestrict (In false) _ (hInner e f false).1 (hInner e f false).2
  have hI₁ := hRestrict (In true) _ (hInner e f true).1 (hInner e f true).2
  have hO₀ := hRestrict (Out false) _ (hOuter e f false).1 (hOuter e f false).2
  have hO₁ := hRestrict (Out true) _ (hOuter e f true).1 (hOuter e f true).2
  have hzNorm : ‖z₀‖ ≤ 3*P := norm_dyson_band_phase_point_le_three_commonCap x ht hv₁ hMass₁ k₁ hBand₁
    hP hN hT hInv ha (σ:=1) (q:=ε) (Or.inl rfl) hε.le (by linarith only [hε]) hz₀
    (by simpa only [one_mul] using hEndpointPhase)
  have hNo : ∀ᵐ p : ℝ×ℝ ∂μ,p.2 ≠ c := by
    have hN : ∀ᵐ r : ℝ ∂volume,r ≠ c := ae_iff.mpr (by simp)
    have hProd : ∀ᵐ p : ℝ×ℝ ∂(volume : Measure ℝ).prod volume,p.2 ≠ c :=
      Measure.quasiMeasurePreserving_snd.ae hN
    exact ae_restrict_of_ae hProd
  have hDom : ∀ᵐ p ∂μ,‖F p‖ ≤ C*(‖Ka p‖+‖Kb p‖)+‖In false p‖+‖In true p‖+‖Out false p‖+‖Out true p‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc),hNo] with p hp hpc
    let q : Ioi (0:ℝ) := ⟨p.1,hp.1.1⟩
    let r : Ioi (0:ℝ) := ⟨p.2,hε.trans hp.2.1⟩
    have hwEq : positiveCurveExtension W s₁ p.1=W q := positiveCurveExtension_of_pos W _ q.prop
    have hvEq : positiveCurveExtension Z s₂ p.2=Z r := positiveCurveExtension_of_pos Z _ r.prop
    have hwU : 0 < (positiveCurveExtension W s₁ p.1).im := hwEq.symm ▸ hWUpper q
    have hvU : 0 < (positiveCurveExtension Z s₂ p.2).im := hvEq.symm ▸ hZUpper r
    have hwNorm : ‖positiveCurveExtension W s₁ p.1‖ ≤ 3*P := by
      rw [hwEq]
      exact norm_dyson_band_phase_point_le_three_commonCap x ht hv₁ hMass₁ k₁ hBand₁ hP hN hT hInv ha
        (σ:= -1) (q:=q.val) (Or.inr rfl) q.prop.le hp.1.2.le (hWUpper q)
        (by simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hWPhase q)
    have hvNorm : ‖positiveCurveExtension Z s₂ p.2‖ ≤ 3*P := by
      rw [hvEq]
      exact norm_dyson_band_phase_point_le_three_commonCap x ht hv₂ hMass₂ k₂ hBand₂ hP hN hT hInv hb
        (σ:=1) (q:=r.val) (Or.inl rfl) r.prop.le hp.2.2 (hZUpper r)
        (by simpa only [one_mul] using hZPhase r)
    have hwNe : positiveCurveExtension W s₁ p.1 ≠ z₀ := by
      rw [hwEq]
      intro he
      have hh := congrArg (fun z => (finiteDysonPhase t a x z).re) he
      dsimp only [a] at hh
      rw [hWPhase q,hEndpointPhase] at hh
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hh
      change (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re-p.1=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re+(P^2)⁻¹ at hh
      have hPos : 0 < (P^2)⁻¹ := hε
      linarith only [hh,hp.1.1,hPos]
    have hvNe : positiveCurveExtension Z s₂ p.2 ≠ z₀ := by
      rw [hvEq]
      intro he
      have hh := hZPhase r
      rw [he] at hh
      have hcr : c=r.val := by
        dsimp only [c,s₂,b]
        rw [hh]
        simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re]
        ring
      exact hpc hcr.symm
    exact norm_dysonDampedSignedGraphResiduePhaseKernel_le_two_color_logs x ht a b W Z s₁ s₂ z₀ e f p hwU hvU hδ
      (fun j => signed_endpoint_ne_of_upper hwU hz₀ hwNe e j)
      (fun j => signed_endpoint_ne_of_upper hvU hz₀ hvNe f j)
      (fun j => norm_observation_slope_signed_sub_le_one ht hP1 hInv hShift hwNorm hzNorm e j)
      (fun j => norm_observation_slope_signed_sub_le_one ht hP1 hInv hShift hvNorm hzNorm f j)
  have hM : AEStronglyMeasurable F μ :=
    (measurable_dysonDampedSignedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ e f).aestronglyMeasurable
  obtain ⟨hFI,hFB⟩ := integral_norm_le_damped_log_majorant F Ka Kb (In false) (In true) (Out false) (Out true) hC0
    hKa.1 hKb.1 hI₀.1 hI₁.1 hO₀.1 hO₁.1 hM hKa.2 hKb.2 hI₀.2 hI₁.2 hO₀.2 hO₁.2 hDom
  refine ⟨hFI,hFB.trans ?_⟩
  have hScale := mul_le_mul_of_nonneg_right hCUpper
    (show 0 ≤ 2*((2*10^25:ℝ)*(Real.log P)^4) by positivity)
  nlinarith only [hScale,pow_nonneg hLog0 5]

end
end AggarwalHuang
