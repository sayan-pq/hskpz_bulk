import AggarwalHuang.DysonArcTwoPoleBranchCancellation
import AggarwalHuang.CurveExponentialTwoPoleArm
import AggarwalHuang.DysonGraphResidueLogCut

/-! # Full complex exponential and rational branch defects have one exact coefficient -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def cancelledExponentialTwoPolePrimitive (δ : ℝ) (w v z : ℂ) : ℂ :=
  ((Complex.exp ((δ:ℂ)*w)-Complex.exp ((δ:ℂ)*v))*Complex.log (w-z)+
    Complex.exp ((δ:ℂ)*w)*exponentialLogRemainder ((δ:ℂ)*(w-z))-
    Complex.exp ((δ:ℂ)*v)*exponentialLogRemainder ((δ:ℂ)*(v-z)))/(w-v)

theorem hasDerivAt_cancelledExponentialTwoPolePrimitive {δ : ℝ} (hδ : 0 < δ)
    {w v z : ℂ} (hwv : w ≠ v) (hW : w-z ∈ Complex.slitPlane) (hV : z ≠ v) :
    HasDerivAt (cancelledExponentialTwoPolePrimitive δ w v)
      (dslope (fun y : ℂ => Complex.exp ((δ:ℂ)*y)) v z/(z-w)) z := by
  have hL := ((Complex.hasDerivAt_log hW).comp z ((hasDerivAt_id z).const_sub w)).const_mul
    (Complex.exp ((δ:ℂ)*w)-Complex.exp ((δ:ℂ)*v))
  have hS (a : ℂ) := ((hasDerivAt_exponentialLogRemainder ((δ:ℂ)*(a-z))).comp z
    (((hasDerivAt_id z).const_sub a).const_mul (δ:ℂ))).const_mul (Complex.exp ((δ:ℂ)*a))
  have hwz := Complex.slitPlane_ne_zero hW
  have hvz : v-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hV)
  have hd : (δ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hE (a : ℂ) : Complex.exp ((δ:ℂ)*a)*Complex.exp (-((δ:ℂ)*(a-z)))=
      Complex.exp ((δ:ℂ)*z) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  have hS' (a : ℂ) (ha : a-z ≠ 0) : HasDerivAt
      (fun y : ℂ => Complex.exp ((δ:ℂ)*a)*exponentialLogRemainder ((δ:ℂ)*(a-y)))
      (-(Complex.exp ((δ:ℂ)*z)-Complex.exp ((δ:ℂ)*a))/(a-z)) z := by
    convert hS a using 1
    · rfl
    rw [exponentialLogRemainderSlope_of_ne (mul_ne_zero hd ha),←hE a]
    field_simp [ha,hd]
  have h := ((hL.add (hS' w hwz)).sub (hS' v hvz)).div_const (w-v)
  convert h using 1
  · rfl
  rw [dslope_of_ne _ hV,slope_def_field]
  field_simp [sub_ne_zero.mpr hwv,hwz,hvz,sub_ne_zero.mpr hV,
    sub_ne_zero.mpr (show z ≠ w from fun he => hwz (by rw [he];ring))]
  ring

theorem cancelledExponentialTwoPolePrimitive_reflection {δ : ℝ} (hδ : 0 < δ)
    {w v z : ℂ} (hw : w-z ≠ 0) (hwStar : w-conj z ≠ 0)
    (hv : v-z ≠ 0) (hvStar : v-conj z ≠ 0) :
    cancelledExponentialTwoPolePrimitive δ w v z-
        cancelledExponentialTwoPolePrimitive δ w v (conj z)=
      (exponentialArmLogCut δ w v z-
        Complex.exp ((δ:ℂ)*v)*rationalArmLogCut w v z)/(w-v) := by
  unfold cancelledExponentialTwoPolePrimitive exponentialArmLogCut exponentialLogPrimitive rationalArmLogCut
  rw [Complex.log_ofReal_mul hδ hw,Complex.log_ofReal_mul hδ hwStar,
    Complex.log_ofReal_mul hδ hv,Complex.log_ofReal_mul hδ hvStar]
  ring

theorem DysonContourArc.exponential_branch_defect_eq_weighted_rational_defect
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (U : DysonContourArc a b)
    {w v : ℂ} (hwv : w ≠ v)
    (hW : ∀ r ∈ Icc a b,w-U.path r ∈ Complex.slitPlane)
    (hWStar : ∀ r ∈ Icc a b,w-conj (U.path r) ∈ Complex.slitPlane)
    (hV : v ∉ U.path '' Icc a b) (hVStar : v ∉ U.conjugate.path '' Icc a b) :
    (U.integral (fun z => Complex.exp ((δ:ℂ)*z)/((z-w)*(z-v)))-
      U.conjugate.integral (fun z => Complex.exp ((δ:ℂ)*z)/((z-w)*(z-v))))-
      (exponentialArmLogCut δ w v (U.path b)-exponentialArmLogCut δ w v (U.path a))/(w-v)=
    Complex.exp ((δ:ℂ)*v)*
      ((U.integral (fun z => 1/((z-w)*(z-v)))-
        U.conjugate.integral (fun z => 1/((z-w)*(z-v))))-
      (rationalArmLogCut w v (U.path b)-rationalArmLogCut w v (U.path a))/(w-v)) := by
  let f : ℂ → ℂ := fun z => Complex.exp ((δ:ℂ)*z)
  have hf : Differentiable ℂ f := Complex.differentiable_exp.comp (differentiable_id.const_mul (δ:ℂ))
  have hEndpoint (V : DysonContourArc a b)
      (hW : ∀ r ∈ Icc a b,w-V.path r ∈ Complex.slitPlane)
      (hV : v ∉ V.path '' Icc a b) :
      regularizedTwoPolePrimitive f w v (V.path b)-regularizedTwoPolePrimitive f w v (V.path a)=
      cancelledExponentialTwoPolePrimitive δ w v (V.path b)-
        cancelledExponentialTwoPolePrimitive δ w v (V.path a) := by
    let K : ℂ → ℂ := fun z => dslope f v z/(z-w)
    have hKC : ContinuousOn K (V.path '' Icc a b) := by
      apply (differentiable_dslope_entire hf v).continuous.continuousOn.div
        (continuousOn_id.sub continuousOn_const)
      rintro _ ⟨r,hr,rfl⟩
      exact sub_ne_zero.mpr fun he => Complex.slitPlane_ne_zero (hW r hr) (by change V.path r=w at he;rw [he];ring)
    have hQ := V.integral_eq_sub_of_primitive hab
      (fun z hz => hasDerivAt_regularizedTwoPolePrimitive hf (by rcases hz with ⟨r,hr,rfl⟩;exact hW r hr)) hKC
    have hC := V.integral_eq_sub_of_primitive hab
      (fun z hz => hasDerivAt_cancelledExponentialTwoPolePrimitive hδ hwv
        (by rcases hz with ⟨r,hr,rfl⟩;exact hW r hr)
        (fun he => hV (he ▸ hz))) hKC
    exact hQ.symm.trans hC
  have hReg := U.reflected_twoPole_branch_cancellation hab hf hW hWStar hV hVStar
  have hUp := hEndpoint U hW hV
  have hDown := hEndpoint U.conjugate hWStar hVStar
  have hEnds (r : ℝ) (hr : r ∈ Icc a b) := cancelledExponentialTwoPolePrimitive_reflection hδ (w:=w) (v:=v) (z:=U.path r)
    (Complex.slitPlane_ne_zero (hW r hr)) (Complex.slitPlane_ne_zero (hWStar r hr))
    (sub_ne_zero.mpr fun he => hV ⟨r,hr,he.symm⟩)
    (sub_ne_zero.mpr fun he => hVStar ⟨r,hr,he.symm⟩)
  have ha := hEnds a (left_mem_Icc.mpr hab)
  have hb := hEnds b (right_mem_Icc.mpr hab)
  change _=_ at hReg
  dsimp only [f] at hReg hUp hDown
  change regularizedTwoPolePrimitive _ _ _ (conj (U.path b))-
    regularizedTwoPolePrimitive _ _ _ (conj (U.path a))=
    cancelledExponentialTwoPolePrimitive δ w v (conj (U.path b))-
    cancelledExponentialTwoPolePrimitive δ w v (conj (U.path a)) at hDown
  change _=(exponentialArmLogCut δ w v (U.path a)-
    Complex.exp ((δ:ℂ)*v)*rationalArmLogCut w v (U.path a))/(w-v) at ha
  change _=(exponentialArmLogCut δ w v (U.path b)-
    Complex.exp ((δ:ℂ)*v)*rationalArmLogCut w v (U.path b))/(w-v) at hb
  linear_combination hReg+hUp-hDown-ha+hb

end
end AggarwalHuang
