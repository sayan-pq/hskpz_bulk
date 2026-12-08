import AggarwalHuang.DysonStraightCrossCoreEndpointLogRate
import AggarwalHuang.DysonCappedLeftCoreEndpointLogBound

/-! # Source-only fixed endpoint logs for the straight cross-core and actual capped left arm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4200000

theorem eventually_dyson_straight_cross_core_left_fixed_endpoint_log_bounds {m : ℕ}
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
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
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
 :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
    ∀ᶠ T : ℝ in atTop,
      ∀ (_C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀ c : ℝ,u₁+4*r₁<c → u₂+4*r₂<c →
        (∀ q ∈ Icc (-T-1) (-r₂),(C₂.leftArc.path q).re<c) →
      ∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ →
        NativeCoreFarEndpointLogBounds K C₂.leftArc (fun z => I*dysonVerticalCountKernel x t E c z)
          ((10^31:ℝ)*(Real.log P)^5+1) (10000000*Real.log P) := by
  intro r₁ r₂ K
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let Ea := fun color : Bool => if color then a else b
  let H := fun color : Bool => if color then dysonGraphCountIntegrand x t a D₁.graph
    else dysonGraphCountIntegrand x t b D₂.graph
  let zEnd := fun i : Bool => if i then S₂ (-r₂) else S₁ r₁
  have hShiftB : |b-b| ≤ (10000*P^10)⁻¹ := by rw [sub_self,abs_zero];positivity
  let Data (i : Bool) : DysonAscentEndpointLogData P
      (radialFarArmPhaseBranch S₂ hS₂.continuous ‖dysonSaddleHessian x u₂ v₂‖ true) (zEnd i) := by
    cases i
    · exact dyson_radial_cutoff_endpoint_log_data_of_source x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
        hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S₁ S₂ hUpper₁ hPhase₁
        hS₂.continuous hZero₂ hUpper₂ hPhase₂ false true
    · exact dyson_radial_cutoff_endpoint_log_data_of_source x ht hv₂ hv₂ hMass₂ hMass₂ k₂ k₂
        hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hShiftB S₂ S₂ hUpper₂ hPhase₂
        hS₂.continuous hZero₂ hUpper₂ hPhase₂ true true
  have hFarA (i e j : Bool) := dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift D₁
    S₂ hS₂ hSD₂ hZero₂ hUpper₂ hPhase₂ true (zEnd i) (Data i) a (Or.inl rfl) e j false
  have hFarB (i e j : Bool) := dyson_descentGraph_endpointLog_capped_far_integrable_of_source_data_fixed
    x ht hv₂ hv₂ hMass₂ hMass₂ k₂ k₂ hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hShiftB D₂
    S₂ hS₂ hSD₂ hZero₂ hUpper₂ hPhase₂ true (zEnd i) (Data i) b (Or.inl rfl) e j false
  have hAllA := Filter.eventually_all.mpr fun i : Bool => Filter.eventually_all.mpr fun e : Bool =>
    Filter.eventually_all.mpr fun j : Bool => hFarA i e j
  have hAllB := Filter.eventually_all.mpr fun i : Bool => Filter.eventually_all.mpr fun e : Bool =>
    Filter.eventually_all.mpr fun j : Bool => hFarB i e j
  filter_upwards [hAllA,hAllB] with T hAllA hAllB
  intro _C₁ C₂ c hc₁ hc₂ hExterior E hE
  have hOrder : -T-1 ≤ -r₂ := by linarith only [C₂.order]
  have hColor (color : Bool) : NativeCoreFarEndpointLogBounds K C₂.leftArc
      (fun z => I*dysonVerticalCountKernel x t (Ea color) c z)
      ((10^31:ℝ)*(Real.log P)^5+1) (10000000*Real.log P) := by
    let Q := fun z => I*dysonVerticalCountKernel x t (Ea color) c z
    have hQH (q : ℝ) (hq : q ∈ Icc (-T-1) (-r₂)) (e : Bool) :
        Q (dysonConjugateIf e (C₂.leftArc.path q))=H color (dysonConjugateIf e (C₂.leftArc.path q)) := by
      cases color
      · apply (dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht b c D₂.graph
          D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound _ _).symm
        · rw [D₂.graph_re_conjugateIf,re_dysonConjugateIf]
          exact (C₂.left_data q hq).2.2
        · rw [re_dysonConjugateIf];exact hExterior q hq
      · apply (dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht a c D₁.graph
          D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound _ _).symm
        · rw [D₁.graph_re_conjugateIf,re_dysonConjugateIf]
          exact (C₂.left_data q hq).2.1
        · rw [re_dysonConjugateIf];exact hExterior q hq
    have hFarQ (e i j : Bool) :
        IntervalIntegrable (fun q => (if e then C₂.leftArc.conjugate else C₂.leftArc).velocity q*
          (Q ((if e then C₂.leftArc.conjugate else C₂.leftArc).path q)*
            Complex.log ((if e then C₂.leftArc.conjugate else C₂.leftArc).path q-dysonConjugateIf j (K.path (if i then 0 else 1)))))
          volume (-T-1) (-r₂) ∧
        (∫ q in (-T-1)..(-r₂),‖(if e then C₂.leftArc.conjugate else C₂.leftArc).velocity q*
          (Q ((if e then C₂.leftArc.conjugate else C₂.leftArc).path q)*
            Complex.log ((if e then C₂.leftArc.conjugate else C₂.leftArc).path q-dysonConjugateIf j (K.path (if i then 0 else 1))))‖) ≤
          (10^31:ℝ)*(Real.log P)^5+1 := by
      have hSource : IntervalIntegrable (cappedFarEndpointLogNativeKernel C₂ (H color) (zEnd i) true e j false)
          volume (-T-1) (-r₂) ∧
          (∫ q in (-T-1)..(-r₂),‖cappedFarEndpointLogNativeKernel C₂ (H color) (zEnd i) true e j false q‖) ≤
            (10^31:ℝ)*(Real.log P)^5+1 := by
        cases color
        · exact hAllB i e j D₁.graph D₂.graph C₂
        · exact hAllA i e j D₁.graph D₂.graph C₂
      let F := fun q => (if e then C₂.leftArc.conjugate else C₂.leftArc).velocity q*
        (Q ((if e then C₂.leftArc.conjugate else C₂.leftArc).path q)*
          Complex.log ((if e then C₂.leftArc.conjugate else C₂.leftArc).path q-dysonConjugateIf j (K.path (if i then 0 else 1))))
      have hEnd : K.path (if i then 0 else 1)=zEnd i := by cases i <;> simp [K,zEnd,straightDysonContourArc_start,straightDysonContourArc_end]
      have hEq (q : ℝ) (hq : q ∈ uIcc (-T-1) (-r₂)) :
          F q=cappedFarEndpointLogNativeKernel C₂ (H color) (zEnd i) true e j false q := by
        rw [uIcc_of_le hOrder] at hq
        have hH := hQH q hq e
        dsimp only [F]
        rw [hEnd]
        cases e <;> dsimp only [F,cappedFarEndpointLogNativeKernel,cappedFarSignedKernel,
          DysonRealCappedFarArcPair.selectArc,dysonConjugateIf,Bool.false_eq_true] at hH ⊢
        all_goals simp only [Bool.false_eq_true,↓reduceIte] at hH ⊢
        all_goals try dsimp only [DysonContourArc.conjugate]
        all_goals rw [hH]
      refine ⟨hSource.1.congr (fun q hq => (hEq q (uIoc_subset_uIcc hq)).symm),?_⟩
      exact (intervalIntegral.integral_congr (fun q hq => congrArg norm (hEq q hq))).trans_le hSource.2
    have hCore (e j : Bool) := dyson_straight_cross_core_count_endpoint_log_mass_le_commonCap x ht hv₁ hv₂ hMass₁ hMass₂
      D₁ D₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters S₁ S₂ hS₁ hS₂.continuous hZero₁ hZero₂
      hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hc₁ hc₂ (Ea color)
      (by cases color;exact Or.inr rfl;exact Or.inl rfl) true e j
    refine ⟨(fun e i j => (hFarQ e i j).1),(fun e i j => (hFarQ e i j).2),?_,?_⟩
    · intro e j
      have h := (hCore e j).1
      cases e <;> cases j <;> simpa only [K,Q,straightDysonContourArc,DysonContourArc.conjugate,
        dysonConjugateIf,Bool.false_eq_true,if_false,if_true,C₂.left_end,mul_assoc] using h
    · intro e j
      have h := (hCore e j).2.1
      cases e <;> cases j <;> simpa only [K,Q,straightDysonContourArc,DysonContourArc.conjugate,
        dysonConjugateIf,Bool.false_eq_true,if_false,if_true,C₂.left_end,mul_assoc] using h
  rcases hE with hE|hE
  · simpa only [Ea,a,b,if_true,←hE] using hColor true
  · simpa only [Ea,a,b,Bool.false_eq_true,if_false,←hE] using hColor false


theorem eventually_dyson_straight_cross_core_left_fixed_endpoint_log_bound {m : ℕ}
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
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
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
 :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
    ∀ᶠ T : ℝ in atTop,
      ∀ (_C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀ c : ℝ,u₁+4*r₁<c → u₂+4*r₂<c →
        (∀ q ∈ Icc (-T-1) (-r₂),(C₂.leftArc.path q).re<c) →
      ∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ →
        ‖nativeCoreFarFixedEndpointLogPair K C₂.leftArc (fun z => I*dysonVerticalCountKernel x t E c z)‖ ≤
          8*((10^31:ℝ)*(Real.log P)^5+1)+4*(10000000*Real.log P) := by
  intro r₁ r₂ K
  have hSource := eventually_dyson_straight_cross_core_left_fixed_endpoint_log_bounds x ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters S₁ S₂ hS₁ hS₂ hSD₂ hZero₁ hZero₂ hUpper₁ hUpper₂
    hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hA hAP hX ha hb
  filter_upwards [hSource] with T hSource
  intro _C₁ C₂ c hc₁ hc₂ hExterior E hE
  exact (hSource _C₁ C₂ c hc₁ hc₂ hExterior E hE).norm_le (by norm_num) (by linarith only [C₂.order])

end
end AggarwalHuang
