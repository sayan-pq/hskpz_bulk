import AggarwalHuang.DysonCappedLeftCoreEndpointLogBound
import AggarwalHuang.NativeCoreFarEndpointLogIntegrability
import AggarwalHuang.NativeRealStartedCoreFarIdentity
import AggarwalHuang.DysonCappedLeftCoreExteriorCountContinuity

/-! # A source-derived complete four-sheet left core-to-far divided-difference bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3600000

theorem DysonDescentGraphPhaseData.capped_left_core_exterior_divided_difference_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (A : ℝ) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S)) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p)
    (hLeft : Tendsto (fun p => (S p).re) atBot atBot) :
    let r := dysonResidueRadialCutoff x u v P
    let U := c1DysonContourArc S hS hSD (-r) r
    ∀ᶠ T : ℝ in atTop,∀ (G : VerticalGraph) (C : DysonRealCappedFarArcPair S G D.graph r T),
      ∀ c : ℝ,u+4*r<c → (∀ q ∈ Icc (-T-1) (-r),(C.leftArc.path q).re<c) →
        ‖nativeReflectedDividedDifferencePair U C.leftArc
          (fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z)‖ ≤
          (10^33:ℝ)*(Real.log P)^5 := by
  intro r U
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv
    (by linarith only [hP] : 0 < P)).1
  have hEndpoint := D.capped_left_core_fixed_endpoint_log_bounds k hBand hP A hN hT hInv hA hAP hX hE
    S hS hSD hZero hUpper hPhase hOwnCut
  have hBranch := D.capped_left_core_exterior_branch_correction_bound k hBand hP A hN hT hInv hA hAP hX hE
    S hS hSD hZero hUpper hPhase hOwnCut hLeft
  have hLT := hLeft.comp tendsto_neg_atTop_atBot
  filter_upwards [hEndpoint,hBranch,hLT.eventually (eventually_lt_atBot (u-4*r)),
    hLT.eventually (eventually_lt_atBot (-A-1))] with T hEndpoint hBranch hRemote hFar
  intro G C c hc hExterior
  let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
  have hOrderU : -r ≤ r := by linarith only [hr]
  have hOrderV : -T-1 ≤ -r := by linarith only [C.order]
  have hCont := D.capped_left_core_exterior_count_continuity k hBand hP S hS hSD hUpper hPhase hX
    hc T G D.graph C hFar hExterior
  have hData := hEndpoint G C c hc hExterior
  have hBase := D.capped_left_core_signed_cauchy_integrable k hBand hP S hS.continuous hUpper hPhase
    T G D.graph C hRemote
  have hUB : ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc (-r) r),‖U.velocity q‖ ≤ B := by
    obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (-r) r)).exists_bound_of_continuousOn hSD.continuousOn
    exact ⟨B,(ae_restrict_mem measurableSet_Icc).mono (fun q hq => hB q hq)⟩
  have hVB := (C.exists_ae_velocity_bounds hS hSD).1
  have hReal : (C.leftArc.path (-T-1)).im=0 := by rw [C.left_start];exact Complex.ofReal_im _
  have hHU (e : Bool) : ContinuousOn Q ((if e then U.conjugate else U).path '' Icc (-r) r) := by
    cases e
    · exact hCont.1
    · exact hCont.2.2.1
  have hNonreal (e : Bool) (p : ℝ) (_hp : p ∈ Icc (-r) r) :
      ((if e then U.conjugate else U).path p).im ≠ 0 := by
    cases e
    · exact (hUpper p).ne'
    · change -(S p).im ≠ 0
      exact neg_ne_zero.mpr (hUpper p).ne'
  have hLog := hData.endpointLogIntegrable hOrderU hReal hHU hNonreal
  have hIdentity := native_reflected_core_far_pair_eq_fixed_endpoints_and_defect hOrderU hOrderV U C.leftArc
    hUB hVB Q hCont.1 hCont.2.1 hCont.2.2.1 hCont.2.2.2
    (fun e f => (hBase e f).1) (fun e f => (hBase e f).2) hReal hLog
  have hEndpointNorm := hData.norm_le hOrderU hOrderV
  have hBranchNorm := hBranch G C c hExterior
  have hNorm : ‖nativeReflectedDividedDifferencePair U C.leftArc Q‖ ≤
      64*((8*10^25:ℝ)*(Real.log P)^4+1)+
        (8*((10^31:ℝ)*(Real.log P)^5+1)+4*(4000000*Real.log P)) := by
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
