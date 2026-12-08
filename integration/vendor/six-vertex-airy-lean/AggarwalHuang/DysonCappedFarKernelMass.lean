import AggarwalHuang.DysonCappedMixedResidueGeometry
import AggarwalHuang.DysonArcAffineKernelMass
import AggarwalHuang.RadialFarEndpointLogTransfer

/-! # Absolute kernel mass on an actual capped arm is the radial mass plus cap mass -/
namespace AggarwalHuang
open Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

private theorem signed_deriv (S : ℝ → ℂ) (hS : Differentiable ℝ S) (e : Bool) (q : ℝ) :
    HasDerivAt (fun y => dysonConjugateIf e (S y)) (dysonConjugateIf e (deriv S q)) q := by
  cases e
  · exact (hS q).hasDerivAt
  · change HasDerivAt (fun y => star (S y)) (star (deriv S q)) q
    exact (hS q).hasDerivAt.star

private theorem signed_diff (S : ℝ → ℂ) (hS : Differentiable ℝ S) (e : Bool) :
    Differentiable ℝ (fun y => dysonConjugateIf e (S y)) := fun q => (signed_deriv S hS e q).differentiableAt

private theorem signed_cont_deriv (S : ℝ → ℂ) (hS : Differentiable ℝ S)
    (hSD : Continuous (deriv S)) (e : Bool) : Continuous (deriv (fun y => dysonConjugateIf e (S y))) := by
  have h : deriv (fun y => dysonConjugateIf e (S y))=(fun y => dysonConjugateIf e (deriv S y)) :=
    funext fun q => (signed_deriv S hS e q).deriv
  rw [h]
  exact (continuous_dysonConjugateIf e).comp hSD

private theorem native_mass_of_path {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hPath : ∀ q ∈ Icc a b,U.path q=S q) (F : ℂ → ℂ)
    (hF : IntervalIntegrable (fun q => deriv S q*F (S q)) volume a b) :
    IntervalIntegrable (fun q => U.velocity q*F (U.path q)) volume a b ∧
      (∫ q in a..b,‖U.velocity q*F (U.path q)‖)=∫ q in a..b,‖deriv S q*F (S q)‖ := by
  let V := c1DysonContourArc S hS hSD a b
  have hEq : EqOn V.path U.path (Icc a b) := fun q hq => (hPath q hq).symm
  have hMem : ∀ᵐ q : ℝ ∂volume.restrict (uIoc a b),q ∈ Ioo a b := by
    rw [uIoc_of_le hab,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hAE : (fun q => U.velocity q*F (U.path q))=ᵐ[volume.restrict (uIoc a b)]
      (fun q => deriv S q*F (S q)) := by
    filter_upwards [hMem] with q hq
    have hV := U.velocity_eq_of_path_eqOn V hEq hq
    rw [←hV,hPath q ⟨hq.1.le,hq.2.le⟩]
    rfl
  refine ⟨hF.congr_ae hAE.symm,?_⟩
  apply intervalIntegral.integral_congr_ae_restrict
  exact hAE.mono fun _ h => congrArg norm h

private theorem far_interval_data {r T B : ℝ} (hrT : r ≤ T) (left : Bool) (K : ℝ → ℂ)
    (hI : IntegrableOn K (radialFarArm r left) volume)
    (hB : (∫ q in radialFarArm r left,‖K q‖) ≤ B) :
    let a := if left then -T else r
    let b := if left then -r else T
    IntervalIntegrable K volume a b ∧ (∫ q in a..b,‖K q‖) ≤ B := by
  intro a b
  have hab : a ≤ b := by cases left <;> simp only [a,b,Bool.false_eq_true,if_false,if_true] <;> linarith only [hrT]
  have hSub : Ioo a b ⊆ radialFarArm r left := by
    cases left <;> intro q hq
    · exact hq.1
    · exact hq.2
  have hOn : IntegrableOn K (Icc a b) volume := by
    change Integrable K (volume.restrict (Icc a b))
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hI.mono_set hSub
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mpr hOn,?_⟩
  rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioo]
  exact (setIntegral_mono_set hI.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)).trans hB

def cappedFarSignedKernel {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (left e : Bool) (F : ℂ → ℂ) (q : ℝ) : ℂ :=
  dysonConjugateIf e ((C.selectArc left).velocity q)*F (dysonConjugateIf e ((C.selectArc left).path q))

theorem DysonRealCappedFarArcPair.integrable_mass_le_radial_add_cap
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    {GA GB : VerticalGraph} {r T B M : ℝ} (C : DysonRealCappedFarArcPair S GA GB r T)
    (hRT : r < T) (hUpper : ∀ q,0 < (S q).im) (left e : Bool) (F : ℂ → ℂ)
    (hRadial : IntegrableOn (fun q => dysonConjugateIf e (deriv S q)*F (dysonConjugateIf e (S q)))
      (radialFarArm r left) volume)
    (hRB : (∫ q in radialFarArm r left,‖dysonConjugateIf e (deriv S q)*F (dysonConjugateIf e (S q))‖) ≤ B)
    (hCap : IntervalIntegrable (fun y => dysonConjugateIf e I*F (dysonConjugateIf e
      (verticalLinePoint (S (if left then -T else T)).re y))) volume 0 (S (if left then -T else T)).im)
    (hCB : (∫ y in (0:ℝ)..(S (if left then -T else T)).im,
      ‖dysonConjugateIf e I*F (dysonConjugateIf e (verticalLinePoint (S (if left then -T else T)).re y))‖) ≤ M) :
    IntervalIntegrable (cappedFarSignedKernel C left e F) volume
      (if left then -T-1 else r) (if left then -r else T+1) ∧
    (∫ q in (if left then -T-1 else r)..(if left then -r else T+1),
      ‖cappedFarSignedKernel C left e F q‖) ≤ B+M := by
  let SR := fun q => dysonConjugateIf e (S q)
  have hSR := signed_diff S hS e
  have hSRD := signed_cont_deriv S hS hSD e
  have hR := far_interval_data hRT.le left _ hRadial hRB
  let U := if e then (C.selectArc left).conjugate else C.selectArc left
  have hUPath (q : ℝ) : U.path q=dysonConjugateIf e ((C.selectArc left).path q) := by
    cases e <;> rfl
  have hUVel (q : ℝ) : U.velocity q=dysonConjugateIf e ((C.selectArc left).velocity q) := by
    cases e <;> rfl
  have hKernel (q : ℝ) : U.velocity q*F (U.path q)=cappedFarSignedKernel C left e F q := by
    rw [hUPath,hUVel]
    rfl
  have hRadial' : IntervalIntegrable (fun q => deriv SR q*F (SR q)) volume
      (if left then -T else r) (if left then -r else T) := hR.1.congr (fun q _ => by
        change dysonConjugateIf e (deriv S q)*F (SR q)=deriv SR q*F (SR q)
        rw [(signed_deriv S hS e q).deriv])
  have hRB' : (∫ q in (if left then -T else r)..(if left then -r else T),‖deriv SR q*F (SR q)‖) ≤ B := by
    convert hR.2 using 1
    apply intervalIntegral.integral_congr
    intro q _
    dsimp only
    change ‖deriv (fun y => dysonConjugateIf e (S y)) q*F (dysonConjugateIf e (S q))‖=_
    rw [(signed_deriv S hS e q).deriv]
  let W := fun y => dysonConjugateIf e (verticalLinePoint (S (if left then -T else T)).re y)
  have hWD (y : ℝ) : HasDerivAt W (dysonConjugateIf e I) y := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add ((S (if left then -T else T)).re:ℂ)
    have h' : HasDerivAt (verticalLinePoint (S (if left then -T else T)).re) I y := by
      unfold verticalLinePoint
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using h
    cases e
    · exact h'
    · change HasDerivAt (fun y => star (verticalLinePoint (S (if left then -T else T)).re y)) (star I) y
      exact h'.star
  have hWI : IntervalIntegrable (fun y => deriv W y*F (W y)) volume 0 (S (if left then -T else T)).im :=
    hCap.congr (fun y _ => by rw [(hWD y).deriv])
  have hWB : (∫ y in (0:ℝ)..(S (if left then -T else T)).im,‖deriv W y*F (W y)‖) ≤ M := by
    convert hCB using 1
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [(hWD y).deriv]
  have hWDiff : Differentiable ℝ W := fun y => (hWD y).differentiableAt
  have hWCont : Continuous (deriv W) := by
    have hEq : deriv W=(fun _ => dysonConjugateIf e I) := funext fun y => (hWD y).deriv
    rw [hEq]
    exact continuous_const
  cases left
  · change IntervalIntegrable (cappedFarSignedKernel C false e F) volume r (T+1) ∧ _
    let hUr : DysonContourArc r (T+1) := U
    let R := hUr.subarc le_rfl hRT.le (by linarith : T ≤ T+1)
    let V := hUr.subarc hRT.le (by linarith : T ≤ T+1) le_rfl
    have hRad := native_mass_of_path hRT.le R SR hSR hSRD
      (fun q hq => by
        change U.path q=SR q
        rw [hUPath]
        change dysonConjugateIf e (C.rightArc.path q)=_
        rw [C.right_radial q hq]) F hRadial'
    have hVc := V.integrable_and_mass_eq_of_affine_path (hUpper T).ne'
      (show T < T+1 by linarith) W hWDiff hWCont
      (fun q hq => by
        change U.path q=W (affineIntervalParameter (S T).im 0 T (T+1) q)
        rw [hUPath]
        change dysonConjugateIf e (C.rightArc.path q)=_
        rw [C.right_cap q hq]
        rfl) F hWI.symm
    dsimp only [R,V,hUr,DysonContourArc.subarc] at hRad hVc
    have hInt := hRad.1.trans hVc.1
    refine ⟨hInt.congr (fun q _ => hKernel q),?_⟩
    simp_rw [←hKernel]
    change (∫ q in r..(T+1),‖U.velocity q*F (U.path q)‖) ≤ B+M
    rw [←intervalIntegral.integral_add_adjacent_intervals hRad.1.norm hVc.1.norm]
    rw [hRad.2,hVc.2,min_eq_right (hUpper T).le,max_eq_left (hUpper T).le]
    exact add_le_add hRB' hWB
  · change IntervalIntegrable (cappedFarSignedKernel C true e F) volume (-T-1) (-r) ∧ _
    let hUl : DysonContourArc (-T-1) (-r) := U
    let V := hUl.subarc le_rfl (by linarith : -T-1 ≤ -T) (neg_le_neg hRT.le)
    let R := hUl.subarc (by linarith : -T-1 ≤ -T) (neg_le_neg hRT.le) le_rfl
    have hRad := native_mass_of_path (neg_le_neg hRT.le) R SR hSR hSRD
      (fun q hq => by
        change U.path q=SR q
        rw [hUPath]
        change dysonConjugateIf e (C.leftArc.path q)=_
        rw [C.left_radial q hq]) F hRadial'
    have hVc := V.integrable_and_mass_eq_of_affine_path (hUpper (-T)).ne
      (show -T-1 < -T by linarith) W hWDiff hWCont
      (fun q hq => by
        change U.path q=W (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)
        rw [hUPath]
        change dysonConjugateIf e (C.leftArc.path q)=_
        rw [C.left_cap q hq]
        rfl) F hWI
    dsimp only [R,V,hUl,DysonContourArc.subarc] at hRad hVc
    have hInt := hVc.1.trans hRad.1
    refine ⟨hInt.congr (fun q _ => hKernel q),?_⟩
    simp_rw [←hKernel]
    change (∫ q in (-T-1)..(-r),‖U.velocity q*F (U.path q)‖) ≤ B+M
    rw [←intervalIntegral.integral_add_adjacent_intervals hVc.1.norm hRad.1.norm]
    rw [hRad.2,hVc.2,min_eq_left (hUpper (-T)).le,max_eq_right (hUpper (-T)).le]
    calc
      _ ≤ M+B := add_le_add hWB hRB'
      _ = B+M := add_comm _ _

end
end AggarwalHuang
