import AggarwalHuang.DysonSourceNativeResidueGraphCoreBound
import AggarwalHuang.DysonCovarianceScalarNormalization

/-! # The complete original mixed covariance kernel on both intrinsic native cores -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem DysonContourArc.norm_scaled_four_reflected_double_integral_le
    {a b c d B : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (F : ℂ → ℂ → ℂ) (α : ℂ)
    (hI : ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hB : ∀ e f : Bool,(∫ p,‖α*dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) F p‖
        ∂(volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) ≤ B) :
    ‖α*nativeFourReflectedDoubleIntegral U V F‖ ≤ 4*B := by
  have hSector (e f : Bool) : ‖α*(if e then U.conjugate else U).integral
      (fun z => (if f then V.conjugate else V).integral (F z))‖ ≤ B := by
    rw [(if e then U.conjugate else U).double_integral_eq_product (if f then V.conjugate else V) hab hcd F (hI e f),
      ←integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (hB e f)
  have h00 := hSector false false
  have h01 := hSector false true
  have h10 := hSector true false
  have h11 := hSector true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [mul_add,mul_sub,mul_sub]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h00 h01)) h10)) h11).trans
      (by ring_nf;exact le_rfl))

theorem dyson_halfPhase_window_combined_cross_intrinsic_core_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P cR cL : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (Sb Sa : ℝ → ℂ) (hDiffb : Differentiable ℝ Sb) (hDiffa : Differentiable ℝ Sa)
    (hVelb : Continuous (deriv Sb)) (hVela : Continuous (deriv Sa))
    (hUpperb : ∀ r,0 < (Sb r).im) (hUppera : ∀ r,0 < (Sa r).im)
    (hPhaseb : ∀ r,finiteDysonPhase t b x (Sb r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+
      ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hPhasea : ∀ r,finiteDysonPhase t a x (Sa r)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+
      ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (haCap : |a| ≤ P) (hbCap : |b| ≤ P) (hRight : 3*P < cR) (hLeft : cL < -(3*P)) :
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let U := c1DysonContourArc Sb hDiffb hVelb (-rb) rb
    let V := c1DysonContourArc Sa hDiffa hVela (-ra) ra
    let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b cR cL
    let μ := ((volume : Measure ℝ).restrict (Ioc (-rb) rb)).prod (volume.restrict (Ioc (-ra) ra))
    (∀ e f : Bool,
      Integrable (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F) μ ∧
      (∫ p,‖dysonCovarianceOuterPrefactor t*dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) F p‖ ∂μ) ≤
          400000000000000000000000*(Real.log P)^3) ∧
    ‖dysonCovarianceOuterPrefactor t*nativeFourReflectedDoubleIntegral U V F‖ ≤
      2000000000000000000000000*(Real.log P)^3 := by
  intro rb ra U V F μ
  let B := 200000000000000000000000*(Real.log P)^3
  have hP0 : 0 < P := by linarith only [hP]
  have hrb := (dysonResidueRadialCutoff_properties x u₂ hv₂ hP0).1
  have hra := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1
  change 0 < rb at hrb
  change 0 < ra at hra
  have hMeasure : μ=(volume.prod volume).restrict (Icc (-rb) rb ×ˢ Icc (-ra) ra) := by
    dsimp only [μ]
    rw [restrict_Ioc_eq_restrict_Icc,restrict_Ioc_eq_restrict_Icc,Measure.prod_restrict]
  have hGraph : ∀ y,0 < y →
      (finiteDysonPhase t b x (DB.graph.path y)).im=(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t b x (DB.graph.path y)).re ≤ (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re := by
    intro y hy
    simpa only [hGraph₂] using DB.phase y hy
  have hEven : ∀ y,(DB.graph.path (-y)).re=(DB.graph.path y).re := by
    intro y
    rw [DB.reflection,Complex.conj_re]
  have hEach (e f : Bool) :
      Integrable (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F) μ ∧
      (∫ p,‖dysonCovarianceOuterPrefactor t*dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) F p‖ ∂μ) ≤
          400000000000000000000000*(Real.log P)^3 := by
    obtain ⟨hGRI,hGRB⟩ := dyson_halfPhase_window_native_graph_residue_core_integrable_bound x ht hv hMass k hHalf
      hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift DB.graph hGraph hEven DA
      Sb Sa hDiffb hDiffa hUpperb hUppera hPhaseb hPhasea haCap hbCap hLeft e f
    obtain ⟨hRGI,hRGB⟩ := dyson_halfPhase_window_native_residue_graph_core_integrable_bound x ht hv hMass k hHalf
      hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift DA DB
      Sb Sa hDiffb hDiffa hUpperb hUppera hPhaseb hPhasea haCap hbCap hRight e f
    let NGR := dysonNativeGraphResidueCoreKernel x DA.graph DB.graph t a b cL Sb Sa e f
    let NRG := dysonNativeResidueGraphCoreKernel x DA.graph DB.graph t a b cR Sb Sa e f
    have hGI : Integrable NGR μ := by rw [hMeasure];exact hGRI
    have hRI : Integrable NRG μ := by rw [hMeasure];exact hRGI
    have hGB : (∫ p,‖NGR p‖ ∂μ) ≤ B := by rw [hMeasure];exact hGRB
    have hRB : (∫ p,‖NRG p‖ ∂μ) ≤ B := by rw [hMeasure];exact hRGB
    let Raw := dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F
    have hEq : Raw=(fun p => (t:ℂ)^2*(NGR p+NRG p)) := by
      funext p
      have hUVel : (if e then U.conjugate else U).velocity p.1=dysonConjugateIf e (deriv Sb p.1) := by cases e <;> rfl
      have hVVel : (if f then V.conjugate else V).velocity p.2=dysonConjugateIf f (deriv Sa p.2) := by cases f <;> rfl
      have hUPath : (if e then U.conjugate else U).path p.1=dysonConjugateIf e (Sb p.1) := by cases e <;> rfl
      have hVPath : (if f then V.conjugate else V).path p.2=dysonConjugateIf f (Sa p.2) := by cases f <;> rfl
      dsimp only [Raw,dysonNativeProductKernel]
      rw [hUVel,hVVel,hUPath,hVPath]
      change dysonConjugateIf e (deriv Sb p.1)*dysonConjugateIf f (deriv Sa p.2)*
          (dysonCovarianceGraphResidueCrossOuterKernel x DA.graph DB.graph t a b cL
            (dysonConjugateIf e (Sb p.1)) (dysonConjugateIf f (Sa p.2))+
           dysonCovarianceResidueGraphCrossOuterKernel x DA.graph DB.graph t a b cR
            (dysonConjugateIf e (Sb p.1)) (dysonConjugateIf f (Sa p.2)))=
        (t:ℂ)^2*(dysonConjugateIf e (deriv Sb p.1)*dysonConjugateIf f (deriv Sa p.2)*
          dysonNormalizedGraphResidueKernel x DA.graph DB.graph t a b cL
            (dysonConjugateIf e (Sb p.1)) (dysonConjugateIf f (Sa p.2))+
          dysonConjugateIf e (deriv Sb p.1)*dysonConjugateIf f (deriv Sa p.2)*
          dysonNormalizedResidueGraphKernel x DA.graph DB.graph t a b cR
            (dysonConjugateIf e (Sb p.1)) (dysonConjugateIf f (Sa p.2)))
      rw [dysonCovarianceGraphResidueCrossOuterKernel_eq_time_sq_normalized,
        dysonCovarianceResidueGraphCrossOuterKernel_eq_time_sq_normalized]
      ring
    have hRawI : Integrable Raw μ := by rw [hEq];exact (hGI.add hRI).const_mul _
    have hDom (p : ℝ×ℝ) : ‖dysonCovarianceOuterPrefactor t*Raw p‖ ≤ ‖NGR p‖+‖NRG p‖ := by
      rw [congrFun hEq p,←mul_assoc,norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_dysonCovarianceOuterPrefactor_mul_time_sq_le_one ht)
        (norm_nonneg _)).trans (by simpa only [one_mul] using norm_add_le (NGR p) (NRG p))
    refine ⟨hRawI,?_⟩
    calc
      _ ≤ ∫ p,(‖NGR p‖+‖NRG p‖) ∂μ := integral_mono (hRawI.const_mul _).norm (hGI.norm.add hRI.norm) hDom
      _ = (∫ p,‖NGR p‖ ∂μ)+(∫ p,‖NRG p‖ ∂μ) := integral_add hGI.norm hRI.norm
      _ ≤ B+B := add_le_add hGB hRB
      _ = _ := by dsimp only [B];ring
  refine ⟨hEach,?_⟩
  have hFour := U.norm_scaled_four_reflected_double_integral_le V
    (neg_le_self hrb.le) (neg_le_self hra.le) F (dysonCovarianceOuterPrefactor t)
    (fun e f => (hEach e f).1) (fun e f => (hEach e f).2)
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  exact hFour.trans (by nlinarith only [show 0 ≤ (Real.log P)^3 by positivity])

end
end AggarwalHuang
