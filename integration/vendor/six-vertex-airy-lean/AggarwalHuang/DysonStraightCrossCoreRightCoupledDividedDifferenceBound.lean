import AggarwalHuang.DysonStraightCrossCoreLeftDividedDifferenceBound
import AggarwalHuang.DysonStraightCoreSourceReversal
import AggarwalHuang.DysonCappedRightCoreCoupledDividedDifferenceBound

/-! # The actual straight cross-core right interaction retains the full coupled exterior count -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4200000

theorem eventually_dyson_straight_cross_core_right_coupled_divided_difference_bound {m : ℕ}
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
    (hRight₁ : Tendsto (fun p => (S₁ p).re) atTop atTop)
    (hRight₂ : Tendsto (fun p => (S₂ p).re) atTop atTop) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
    ∀ᶠ T : ℝ in atTop,
      ∀ (C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (_C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀ cL cR : ℝ,cL<u₁-4*r₁ → cL<u₂-4*r₂ → u₁+4*r₁<cR → u₂+4*r₂<cR →
        (∀ q ∈ Icc r₁ (T+1),cL<(C₁.rightArc.path q).re ∧ (C₁.rightArc.path q).re<cR) →
      ∀ E : ℝ,E=dysonGraphEdge t x u₁ v₁ ∨ E=dysonGraphEdge t x u₂ v₂ →
      ‖nativeReflectedDividedDifferencePair K C₁.rightArc
        (fun z => I*dysonVerticalCountKernel x t E cR z-
          (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E z)‖ ≤ (10^33:ℝ)*(Real.log P)^5 := by
  intro r₁ r₂ K
  let xn := fun i => -x i
  let S₁m := fun q => -conj (S₁ (-q))
  let S₂m := fun q => -conj (S₂ (-q))
  have hP' : 1000000 ≤ P := by linarith only [hP]
  obtain ⟨hS₁m,hSD₁m,hZero₁m,hUpper₁m,hPhase₁m,hOwn₁m,hLeft₁m⟩ :=
    D₁.negConj_reversed_radial_data S₁ hS₁ hSD₁ hZero₁ hUpper₁ hPhase₁ hOwn₁ hRight₁
  obtain ⟨hS₂m,hSD₂m,hZero₂m,hUpper₂m,hPhase₂m,hOwn₂m,_hLeft₂m⟩ :=
    D₂.negConj_reversed_radial_data S₂ hS₂ hSD₂ hZero₂ hUpper₂ hPhase₂ hOwn₂ hRight₂
  have hBand₁m := dyson_saddle_quarter_band_neg_source x ht hv₁ hMass₁ hX k₁ hBand₁
  have hBand₂m := dyson_saddle_quarter_band_neg_source x ht hv₂ hMass₂ hX k₂ hBand₂
  have hr₁m : dysonResidueRadialCutoff xn (-u₁) v₁ P=r₁ := by
    dsimp only [dysonResidueRadialCutoff,xn,r₁]
    rw [dysonSaddleHessian_neg_source,Complex.norm_conj]
  have hr₂m : dysonResidueRadialCutoff xn (-u₂) v₂ P=r₂ := by
    dsimp only [dysonResidueRadialCutoff,xn,r₂]
    rw [dysonSaddleHessian_neg_source,Complex.norm_conj]
  have hXn (i : Fin (m+1)) : |xn i| ≤ A := by simpa only [xn,abs_neg] using hX i
  have hEn₁ : |dysonGraphEdge t xn (-u₁) v₁| ≤ P := by
    simpa only [xn,dysonGraphEdge_neg_source,abs_neg] using ha
  have hEn₂ : |dysonGraphEdge t xn (-u₂) v₂| ≤ P := by
    simpa only [xn,dysonGraphEdge_neg_source,abs_neg] using hb
  have hShiftN : |dysonGraphEdge t xn (-u₂) v₂-dysonGraphEdge t xn (-u₁) v₁| ≤ (10000*P^10)⁻¹ := by
    simpa only [xn,dysonGraphEdge_neg_source,neg_sub_neg] using hShift
  have hCentersN : ‖stieltjesSpectralPoint (-u₁) v₁-stieltjesSpectralPoint (-u₂) v₂‖ ≤
      8*P*|dysonGraphEdge t xn (-u₂) v₂-dysonGraphEdge t xn (-u₁) v₁| := by
    rw [stieltjesSpectralPoint_neg_re,stieltjesSpectralPoint_neg_re]
    simpa only [xn,dysonGraphEdge_neg_source,neg_sub_neg,←map_sub,Complex.norm_conj] using hCenters
  have hBase := eventually_dyson_straight_cross_core_left_exterior_divided_difference_bound xn ht hv₂ hv₁
    (by rw [dysonHeightMass_neg_source];exact hMass₂) (by rw [dysonHeightMass_neg_source];exact hMass₁)
    D₂.negConj D₁.negConj ((m+1)-(k₂+1)) ((m+1)-(k₁+1)) hBand₂m hBand₁m hP hInv hShiftN hCentersN
    S₂m S₁m hS₂m.continuous hS₁m hSD₁m hZero₂m hZero₁m hUpper₂m hUpper₁m hPhase₂m hPhase₁m hOwn₂m hOwn₁m
    hN hT hA hAP hXn hEn₂ hEn₁ hLeft₁m
  dsimp only at hBase
  rw [hr₁m,hr₂m] at hBase
  have hGeo := dyson_straight_cross_core_source_geometry x ht hv₁ hv₂ hMass₁ hMass₂ D₁ D₂ k₁ k₂
    hBand₁ hBand₂ hP' hInv hShift hCenters S₁ S₂ hS₁.continuous hS₂.continuous hZero₁ hZero₂ hUpper₁ hUpper₂
    hPhase₁ hPhase₂ hOwn₁ hOwn₂
  have hr₁ : 0 < r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ (by linarith only [hP] : 0 < P)).1
  have hr₂ : 0 < r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ (by linarith only [hP] : 0 < P)).1
  filter_upwards [hBase,hRight₁.eventually (eventually_gt_atTop A)] with T hBase hFar
  intro C₁ C₂ cL cR hcL₁ hcL₂ hcR₁ hcR₂ hExterior E hE
  obtain ⟨C₁m,hLM₁,hRM₁⟩ := DysonRealCappedFarArcPair.exists_negConj_reversed S₁ hS₁ hSD₁ C₁
  obtain ⟨C₂m,_hLM₂,_hRM₂⟩ := DysonRealCappedFarArcPair.exists_negConj_reversed S₂ hS₂ hSD₂ C₂
  have hEm : -E=dysonGraphEdge t xn (-u₂) v₂ ∨ -E=dysonGraphEdge t xn (-u₁) v₁ := by
    rcases hE with rfl|rfl
    · exact Or.inr (dysonGraphEdge_neg_source x t u₁ v₁).symm
    · exact Or.inl (dysonGraphEdge_neg_source x t u₂ v₂).symm
  have hBound := hBase C₂m C₁m (-cL) (by linarith only [hcL₂]) (by linarith only [hcL₁])
    (by
      intro q hq
      rw [hLM₁ q hq]
      simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg
        (hExterior (-q) ⟨by linarith only [hq.2],by linarith only [hq.1]⟩).1) (-E) hEm
  let QN := fun z => I*dysonVerticalCountKernel xn t (-E) (-cL) z
  let Km := straightDysonContourArc (-conj (S₁ r₁)) (-conj (S₂ (-r₂)))
  simp only [S₁m,S₂m,neg_neg] at hBound
  change ‖nativeReflectedDividedDifferencePair Km C₁m.leftArc QN‖ ≤ _ at hBound
  have hK := straightDysonContourArc_integrals_negConj_swapped (S₂ (-r₂)) (S₁ r₁)
  have hC := C₁.integrals_negConj_reversed hS₁ C₁m hLM₁ hRM₁
  have hRev := nativeReflectedDividedDifferencePair_eq_of_negative_integrals Km C₁m.leftArc K.negConj C₁.rightArc.negConj
    hK.1 hK.2 hC.1 hC.2.1 QN
  have hCore (z : ℂ) (hz : z ∈ K.path '' Icc (0:ℝ) 1) :
      cL<z.re ∧ z.re<cR ∧ ∀ i,z ≠ (x i:ℂ) := by
    obtain ⟨q,hq,rfl⟩ := hz
    have hNear := (hGeo.1 q hq).2.1
    have hRe := (Complex.abs_re_le_norm (K.path q-stieltjesSpectralPoint u₁ v₁)).trans hNear
    rw [Complex.sub_re,stieltjesSpectralPoint_re] at hRe
    refine ⟨?_,?_,?_⟩
    · linarith only [(abs_le.mp hRe).1,hcL₁,hr₁]
    · linarith only [(abs_le.mp hRe).2,hcR₁,hr₁]
    · intro i he
      exact (hGeo.1 q hq).1.ne' (by rw [he];exact Complex.ofReal_im _)
  have hTail (z : ℂ) (hz : z ∈ C₁.rightArc.path '' Icc r₁ (T+1)) :
      cL<z.re ∧ z.re<cR ∧ ∀ i,z ≠ (x i:ℂ) := by
    obtain ⟨q,hq,rfl⟩ := hz
    refine ⟨(hExterior q hq).1,(hExterior q hq).2,?_⟩
    intro i he
    by_cases hqT : q ≤ T
    · have h := congrArg Complex.im he
      rw [C₁.right_radial q ⟨hq.1,hqT⟩,Complex.ofReal_im] at h
      exact (hUpper₁ q).ne' h
    · have h := congrArg Complex.re he
      rw [C₁.right_cap q ⟨le_of_not_ge hqT,hq.2⟩,verticalLinePoint_re,Complex.ofReal_re] at h
      have hxi := (le_abs_self (x i)).trans (hX i)
      rw [←h] at hxi
      exact (not_le_of_gt hFar) hxi
  have hReflect := nativeReflectedDividedDifferencePair_right_coupled_source_reflection x ht E cL cR
    (by norm_num) (by linarith only [C₁.order]) K C₁.rightArc hCore hTail
  rw [hReflect,Complex.norm_conj,←hRev]
  exact hBound

end
end AggarwalHuang
