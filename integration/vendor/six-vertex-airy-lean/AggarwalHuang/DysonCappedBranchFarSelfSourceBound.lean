import AggarwalHuang.DysonCappedOneColorFarSelfRemainder
import AggarwalHuang.DysonSourceCappedSelfPolarizations
import AggarwalHuang.DysonCappedLeftBranchEndpointData
import AggarwalHuang.DysonCappedRightBranchEndpointData
import AggarwalHuang.DysonBoundedVelocityRightBranchReciprocity
import AggarwalHuang.DysonCappedOrientedBranchSelfReduction
import AggarwalHuang.DysonCappedFarVelocityBound
import AggarwalHuang.DysonCappedDistinctAscentCauchy

/-! # Actual finite branch corrections reduce to the named one-color remainder sum

Every quantitative error is source-derived. The distinct real cap coordinates
are finite geometric conditions; the source cofinal-separation theorem supplies
them along arbitrarily large cutoffs. No bound on the retained remainders is
assumed or claimed here.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 5000000

theorem eventually_dyson_capped_branch_far_self_source_bound {m : ℕ}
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
    (hLeft₁ : Tendsto (fun p => (S₁ p).re) atBot atBot)
    (hLeft₂ : Tendsto (fun p => (S₂ p).re) atBot atBot)
    (hRight₁ : Tendsto (fun p => (S₁ p).re) atTop atTop)
    (hRight₂ : Tendsto (fun p => (S₂ p).re) atTop atTop) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ∀ᶠ T : ℝ in atTop,
      ∀(C₁ : DysonRealCappedFarArcPair S₁ D₂.graph D₁.graph r₁ T)
        (C₂ : DysonRealCappedFarArcPair S₂ D₁.graph D₂.graph r₂ T),
      ∀cL cR : ℝ,
      DysonCommonCappedResidueWindow x S₁ S₂ D₁.graph D₂.graph r₁ r₂ T P cL cR C₁ C₂ →
      (S₁ (-T)).re≠(S₂ (-T)).re → (S₁ T).re≠(S₂ T).re →
      ‖((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
          dysonCappedCovarianceBranchCorrection x t a b D₁.graph D₂.graph C₁ C₂-
        (-I/(16*(Real.pi:ℂ)^3))*(dysonCappedOneColorFarSelfRemainder x t a D₁.graph C₁+
          dysonCappedOneColorFarSelfRemainder x t b D₂.graph C₂)‖≤(2*10^35:ℝ)*(Real.log P)^5 := by
  intro r₁ r₂ a b
  let Ha := dysonGraphCountIntegrand x t a D₁.graph
  let Hb := dysonGraphCountIntegrand x t b D₂.graph
  let B := (10^31:ℝ)*(Real.log P)^5+1
  have hP' : 1000000≤P := by linarith only [hP]
  have hP0 : 0<P := by linarith only [hP]
  have hr₁ : 0<r₁ := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1
  have hr₂ : 0<r₂ := (dysonResidueRadialCutoff_properties x u₂ hv₂ hP0).1
  have hObs : a≠b := by
    intro he
    have hPos : 0<(10000*P^10)⁻¹ := by positivity
    change |a-b|=(10000*P^10)⁻¹ at hShift
    rw [he,sub_self,abs_zero] at hShift
    linarith only [hPos,hShift]
  have hFarSelf := eventually_dyson_capped_colored_far_self_remainder_bound x hx ht hv₁ hv₂ hMass₁ hMass₂
    D₁ D₂ k hBand₁ hBand₂ hP hInv hShift hCenters S₁ S₂ hS₁ hSD₁ hS₂ hSD₂
    hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂ hN hT hA hAP hX ha hb
    hLeft₂ hRight₁ hRight₂
  obtain ⟨CL,CR,hCL,hCR,hPolar⟩ := exists_dyson_source_capped_self_polarizations x ht hv₁ hv₂ hMass₁ hMass₂
    k k hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift.le hCenters D₁ D₂
    S₁ S₂ hS₁.continuous hS₂.continuous hZero₁ hZero₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hOwn₁ hOwn₂
    hLeft₁ hLeft₂ hRight₁ hRight₂
  have hEL := eventually_dyson_capped_left_branch_endpoint_data x ht hv₁ hv₂ hMass₁ hMass₂ k k hBand₁ hBand₂
    hP' hN hT hInv hA hAP hX ha hb hShift D₁ D₂ S₁ S₂ hS₁ hSD₁ hZero₁ hUpper₁ hPhase₁
    hS₂ hSD₂ hZero₂ hUpper₂ hPhase₂
  have hER := eventually_dyson_capped_right_branch_endpoint_data x ht hv₁ hv₂ hMass₁ hMass₂ k k hBand₁ hBand₂
    hP' hN hT hInv hA hAP hX ha hb hShift D₁ D₂ S₁ S₂ hS₁ hSD₁ hZero₁ hUpper₁ hPhase₁
    hS₂ hSD₂ hZero₂ hUpper₂ hPhase₂
  have hLog : 1≤Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hLog5 : 1≤(Real.log P)^5 := one_le_pow₀ hLog
  filter_upwards [hFarSelf,hPolar,hEL,hER] with T hFarSelf hPolar hEL hER
  intro C₁ C₂ cL cR W hDL hDR
  have hL₁ : -T-1≤ -r₁ := by linarith only [C₁.order]
  have hL₂ : -T-1≤ -r₂ := by linarith only [C₂.order]
  have hR₁ : r₁≤T+1 := by linarith only [C₁.order]
  have hR₂ : r₂≤T+1 := by linarith only [C₂.order]
  have hSourceL := hEL cL cR C₁ C₂ W hDL
  have hSourceR := hER cL cR C₁ C₂ W hDR
  have hChildL (e f : Bool) := dyson_distinct_capped_radial_ascent_cauchy_integrable_and_ae_avoids
    x ht hv₁ hv₂ hMass₁ hMass₂ hObs S₁ S₂ hS₁.continuous hS₂.continuous hUpper₁ hUpper₂ hPhase₁ hPhase₂
    hLeft₁ hRight₁ hLeft₂ hRight₂ hr₁ hr₂ D₂.graph D₁.graph C₁ C₂ true hDL e f
  have hChildR (e f : Bool) := dyson_distinct_capped_radial_ascent_cauchy_integrable_and_ae_avoids
    x ht hv₂ hv₁ hMass₂ hMass₁ hObs.symm S₂ S₁ hS₂.continuous hS₁.continuous hUpper₂ hUpper₁ hPhase₂ hPhase₁
    hLeft₂ hRight₂ hLeft₁ hRight₁ hr₂ hr₁ D₁.graph D₂.graph C₂ C₁ false hDR.symm e f
  have hLC (e : Bool) := continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht a D₁.graph
    D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₁.reflection C₁.leftArc (W.nodes₁ true)
      (fun q hq=>(C₁.left_data q hq).2.2.ne') e
  have hLD (e : Bool) := continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht a D₁.graph
    D₁.bounded_re D₁.velocity_measurable D₁.velocity_bound D₁.reflection C₂.leftArc (W.nodes₂ true)
      (fun q hq=>(C₂.left_data q hq).2.1.ne') e
  have hRC (e : Bool) := continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht b D₂.graph
    D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound D₂.reflection C₂.rightArc (W.nodes₂ false)
      (fun q hq=>(C₂.right_data q hq).2.2.ne) e
  have hRD (e : Bool) := continuousOn_dysonGraphCountIntegrand_signed_arc_of_nodes x ht b D₂.graph
    D₂.bounded_re D₂.velocity_measurable D₂.velocity_bound D₂.reflection C₁.rightArc (W.nodes₁ false)
      (fun q hq=>(C₁.right_data q hq).2.1.ne) e
  have hBaseL (e f : Bool) : Integrable (fun p:ℝ×ℝ=>
      (dysonConjugateIf e (C₁.leftArc.path p.1)-dysonConjugateIf f (C₂.leftArc.path p.2))⁻¹)
      ((volume.restrict (Icc (-T-1) (-r₁))).prod (volume.restrict (Icc (-T-1) (-r₂)))) := by
    simpa only [DysonRealCappedFarArcPair.selectArc,if_true] using (hChildL e f).1
  have hNoL (e f : Bool) : ∀ᵐp:ℝ×ℝ∂(volume.restrict (Icc (-T-1) (-r₁))).prod (volume.restrict (Icc (-T-1) (-r₂))),
      dysonConjugateIf e (C₁.leftArc.path p.1)≠dysonConjugateIf f (C₂.leftArc.path p.2) := by
    simpa only [DysonRealCappedFarArcPair.selectArc,if_true] using (hChildL e f).2.2.2
  have hBaseR (e f : Bool) : Integrable (fun p:ℝ×ℝ=>
      (dysonConjugateIf e (C₂.rightArc.path p.1)-dysonConjugateIf f (C₁.rightArc.path p.2))⁻¹)
      ((volume.restrict (Icc r₂ (T+1))).prod (volume.restrict (Icc r₁ (T+1)))) := by
    simpa only [DysonRealCappedFarArcPair.selectArc,Bool.false_eq_true,if_false] using (hChildR e f).1
  have hNoR (e f : Bool) : ∀ᵐp:ℝ×ℝ∂(volume.restrict (Icc r₂ (T+1))).prod (volume.restrict (Icc r₁ (T+1))),
      dysonConjugateIf e (C₂.rightArc.path p.1)≠dysonConjugateIf f (C₁.rightArc.path p.2) := by
    simpa only [DysonRealCappedFarArcPair.selectArc,Bool.false_eq_true,if_false] using (hChildR e f).2.2.2
  have hLB := (C₁.exists_ae_velocity_bounds hS₁ hSD₁).1
  have hLD' := (C₂.exists_ae_velocity_bounds hS₂ hSD₂).1
  have hRB := (C₂.exists_ae_velocity_bounds hS₂ hSD₂).2
  have hRD' := (C₁.exists_ae_velocity_bounds hS₁ hSD₁).2
  have hLRec := native_reflected_branch_reciprocity_of_bounded_velocity_and_log_integrable
    hL₁ hL₂ C₁.leftArc C₂.leftArc hLB hLD' Ha (hLC false) (hLD false) (hLC true) (hLD true)
    hBaseL hNoL hSourceL.2
  have hRRec := native_right_reflected_branch_reciprocity_of_bounded_velocity_and_log_integrable
    hR₂ hR₁ C₂.rightArc C₁.rightArc hRB hRD' Hb (hRC false) (hRD false) (hRC true) (hRD true)
    hBaseR hNoR hSourceR.2
  let Err := nativeReflectedDividedDifferencePair CR CR Hb-nativeReflectedDividedDifferencePair CL CL Ha+
    2*(nativeReflectedEndpointLogPair C₁.leftArc C₂.leftArc Ha-nativeRightReflectedEndpointLogPair C₂.rightArc C₁.rightArc Hb)
  have hExactRaw := dyson_capped_branch_correction_exact_oriented_connector_split x t a b D₁.graph D₂.graph C₁ C₂ CL CR
    hLRec hRRec (hPolar C₁ C₂).1 (by linear_combination (hPolar C₁ C₂).2)
  have hExact : 2*(nativeRightReflectedBranchCorrectionPair C₁.rightArc C₂.rightArc Hb-
    nativeReflectedBranchCorrectionPair C₂.leftArc C₁.leftArc Ha)=
      dysonCappedColoredFarSelfCombination x t a b D₁.graph D₂.graph C₁ C₂+Err := by
    dsimp only [Err]
    linear_combination hExactRaw
  have hEN : ‖Err‖≤4000000+32*B := by
    have hDouble : ‖(2:ℂ)*(nativeReflectedEndpointLogPair C₁.leftArc C₂.leftArc Ha-
        nativeRightReflectedEndpointLogPair C₂.rightArc C₁.rightArc Hb)‖≤
        2*(‖nativeReflectedEndpointLogPair C₁.leftArc C₂.leftArc Ha‖+
          ‖nativeRightReflectedEndpointLogPair C₂.rightArc C₁.rightArc Hb‖) := by
      rw [norm_mul]
      norm_num only [Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    have hTri := (norm_add_le (nativeReflectedDividedDifferencePair CR CR Hb-nativeReflectedDividedDifferencePair CL CL Ha)
      (2*(nativeReflectedEndpointLogPair C₁.leftArc C₂.leftArc Ha-nativeRightReflectedEndpointLogPair C₂.rightArc C₁.rightArc Hb))).trans
      (add_le_add (norm_sub_le _ _) hDouble)
    norm_num only [Complex.norm_ofNat] at hTri
    have hLN := hSourceL.1
    have hRN := hSourceR.1
    change ‖nativeReflectedEndpointLogPair C₁.leftArc C₂.leftArc Ha‖≤8*B at hLN
    change ‖nativeRightReflectedEndpointLogPair C₂.rightArc C₁.rightArc Hb‖≤8*B at hRN
    change ‖nativeReflectedDividedDifferencePair CL CL Ha‖≤2000000 at hCL
    change ‖nativeReflectedDividedDifferencePair CR CR Hb‖≤2000000 at hCR
    dsimp only [Err]
    linarith only [hTri,hCL,hCR,hLN,hRN]
  have hCoeff : ‖-I/(16*(Real.pi:ℂ)^3)‖≤1 := by
    have hPi1 : 1≤Real.pi := by linarith only [Real.pi_gt_three]
    have hCube : 1≤Real.pi^3 := one_le_pow₀ hPi1
    have hDen : 1≤16*Real.pi^3 := by linarith only [hCube]
    simpa only [norm_div,norm_neg,Complex.norm_I,norm_mul,norm_pow,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] using
      (div_le_one (by positivity : 0<16*Real.pi^3)).mpr hDen
  have hRem := dyson_capped_branch_correction_remainder_identity x ht.ne' a b D₁.graph D₂.graph C₁ C₂ Err hExact
  rw [hRem,norm_mul]
  calc
    _≤‖dysonCappedColoredFarSelfCombination x t a b D₁.graph D₂.graph C₁ C₂-
        (dysonCappedOneColorFarSelfRemainder x t a D₁.graph C₁+dysonCappedOneColorFarSelfRemainder x t b D₂.graph C₂)+Err‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hCoeff
    _≤(10^35:ℝ)*(Real.log P)^5+(4000000+32*B) :=
      (norm_add_le _ _).trans (add_le_add (hFarSelf C₁ C₂ cL cR W) hEN)
    _≤(2*10^35:ℝ)*(Real.log P)^5 := by dsimp only [B];nlinarith only [hLog5]

end
end AggarwalHuang
