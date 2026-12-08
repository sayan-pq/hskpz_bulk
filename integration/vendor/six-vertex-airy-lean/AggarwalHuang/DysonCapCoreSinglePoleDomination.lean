import AggarwalHuang.DysonFarRightCapSinglePoleMassBounds

/-! # A common compact-core cap majorant retaining actual single-pole masses -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

def dysonCapCoreSinglePoleConstant (t a b BA BB : ℝ) : ℝ :=
  1+Real.exp (((a-b)/t)*|(a+b)/2|)+
    Real.exp (((a-b)/t)*(BA+|(a+b)/2|))+
      Real.exp (((a-b)/t)*(BB+|(a+b)/2|))

private theorem cap_core_single_pole_scalar_domination
    {mA mB lead invD invCap c0 cA cB K : ℝ}
    (hmA : 0 ≤ mA) (hmB : 0 ≤ mB) (hLead : 0 ≤ lead) (hLeadSum : lead ≤ mA+mB)
    (hInvD : 0 ≤ invD) (_hInvCap : 0 ≤ invCap) (hInvCapOne : invCap ≤ 1)
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (hK : 0 ≤ K)
    (h0K : c0 ≤ K) (hAK : cA ≤ K) (hBK : cB ≤ K) :
    c0*invD*lead+invCap*(cA*mA+cB*mB) ≤ K*invD*(mA+mB)+K*mA+K*mB := by
  have hFirst : c0*invD*lead ≤ K*invD*(mA+mB) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0K hInvD) hLead).trans
      (mul_le_mul_of_nonneg_left hLeadSum (mul_nonneg hK hInvD))
  have hInside : 0 ≤ cA*mA+cB*mB := add_nonneg (mul_nonneg hcA hmA) (mul_nonneg hcB hmB)
  have hSecond : invCap*(cA*mA+cB*mB) ≤ K*mA+K*mB := by
    have hOne := mul_le_mul_of_nonneg_right hInvCapOne hInside
    have hSum := add_le_add (mul_le_mul_of_nonneg_right hAK hmA) (mul_le_mul_of_nonneg_right hBK hmB)
    have hOne' : invCap*(cA*mA+cB*mB) ≤ cA*mA+cB*mB := by simpa only [one_mul] using hOne
    exact hOne'.trans hSum
  linarith only [hFirst,hSecond]

theorem norm_dyson_combined_cap_core_le_singlePole_majorant {n : ℕ}
    (x : Fin n → ℝ) {t a b L : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hL : 0 < L) (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (cR cL : ℝ) (cap z : ℂ) (capLeft first : Bool)
    (hCapNodes : ∀ i,cap ≠ (x i:ℂ)) (hZNodes : ∀ i,z ≠ (x i:ℂ))
    (hCapA : if capLeft then cap.re ≤ (GA.path cap.im).re else (GA.path cap.im).re < cap.re)
    (hCapB : if capLeft then cap.re ≤ (GB.path cap.im).re else (GB.path cap.im).re < cap.re)
    (hCapSign : if capLeft then cap.re ≤ 0 else 0 ≤ cap.re)
    (hRCap : cap.re < cR) (hRZ : z.re < cR) (hLCap : cL < cap.re) (hLZ : cL < z.re)
    (hExtA : BA+L/2 ≤ |cap.re|) (hExtB : BB+L/2 ≤ |cap.re|)
    (hGap : L/2 ≤ ‖cap-z‖)
    (hOffA : (GA.path z.im).re ≠ z.re) (hOffB : (GB.path z.im).re ≠ z.re)
    (hInvA : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a cap)⁻¹‖ ≤ 1)
    (hInvB : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b cap)⁻¹‖ ≤ 1) :
    let E := if first then a else b
    let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
    let mA := gaussianGraphSinglePoleAbsoluteMass GA (dysonStartingPolynomial x) t a z
    let mB := gaussianGraphSinglePoleAbsoluteMass GB (dysonStartingPolynomial x) t b z
    let K0 := dysonCapCoreSinglePoleConstant t a b BA BB
    ‖if first then dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL cap z else
      dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z cap‖ ≤
      (4*C/L^2)*(K0*‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹‖*(mA+mB)+
        K0*mA+K0*mB) := by
  intro E C mA mB K0
  let Fa := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  let R0 := Real.exp (((a-b)/t)*|(a+b)/2|)
  let RA := Real.exp (((a-b)/t)*(BA+|(a+b)/2|))
  let RB := Real.exp (((a-b)/t)*(BB+|(a+b)/2|))
  have hmA : 0 ≤ mA := integral_nonneg (fun _ => norm_nonneg _)
  have hmB : 0 ≤ mB := integral_nonneg (fun _ => norm_nonneg _)
  have hK : 0 ≤ K0 := by dsimp only [K0,dysonCapCoreSinglePoleConstant];positivity
  have h1K : (1:ℝ) ≤ K0 := by
    dsimp only [K0,dysonCapCoreSinglePoleConstant]
    linarith only [Real.exp_nonneg (((a-b)/t)*|(a+b)/2|),Real.exp_nonneg (((a-b)/t)*(BA+|(a+b)/2|)),
      Real.exp_nonneg (((a-b)/t)*(BB+|(a+b)/2|))]
  have hR0K : R0 ≤ K0 := by
    dsimp only [R0,K0,dysonCapCoreSinglePoleConstant]
    linarith only [Real.exp_nonneg (((a-b)/t)*(BA+|(a+b)/2|)),Real.exp_nonneg (((a-b)/t)*(BB+|(a+b)/2|))]
  have hRAK : RA ≤ K0 := by
    dsimp only [RA,K0,dysonCapCoreSinglePoleConstant]
    linarith only [Real.exp_nonneg (((a-b)/t)*|(a+b)/2|),Real.exp_nonneg (((a-b)/t)*(BB+|(a+b)/2|))]
  have hRBK : RB ≤ K0 := by
    dsimp only [RB,K0,dysonCapCoreSinglePoleConstant]
    linarith only [Real.exp_nonneg (((a-b)/t)*|(a+b)/2|),Real.exp_nonneg (((a-b)/t)*(BA+|(a+b)/2|))]
  have hCoeff : 0 ≤ 4*C/L^2 := by dsimp only [C];positivity
  cases capLeft <;> cases first
  · have h := norm_dyson_combined_cross_far_right_cap_second_le_with_single_pole_masses x ht hab hL GA GB
      hBA hVA hMA hBB hVB hMB cR cL cap z hCapNodes hZNodes hCapA hCapB hRCap hRZ hLCap hLZ
      hExtA hExtB hGap hOffA hOffB
    have hs := cap_core_single_pole_scalar_domination hmA hmB hmB (le_add_of_nonneg_left hmA)
      (norm_nonneg ((Fb z)⁻¹)) (norm_nonneg ((Fa cap)⁻¹)) hInvA (by norm_num : (0:ℝ)≤1) (Real.exp_nonneg _) hK h1K h1K hRAK
    dsimp only [E,Bool.false_eq_true,if_false]
    apply h.trans
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul,mul_one,mA,mB,RA,Fa,Fb,Bool.false_eq_true,if_false,if_true,add_comm] using hs) hCoeff
  · have h := norm_dyson_combined_cross_far_right_cap_first_le_with_single_pole_masses x ht hab hL GA GB
      hBA hVA hMA hBB hVB hMB cR cL cap z hCapNodes hZNodes hCapA hCapB hRCap hRZ hLCap hLZ hCapSign
      hExtA hExtB hGap hOffA hOffB
    have hs := cap_core_single_pole_scalar_domination hmA hmB hmB (le_add_of_nonneg_left hmA)
      (norm_nonneg ((Fa z)⁻¹)) (norm_nonneg ((Fb cap)⁻¹)) hInvB (Real.exp_nonneg _) (by norm_num : (0:ℝ)≤1) hK hR0K hRBK h1K
    dsimp only [E,if_true]
    apply h.trans
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul,mul_one,mA,mB,R0,RB,Fa,Fb,Bool.false_eq_true,if_false,if_true,add_comm] using hs) hCoeff
  · have h := norm_dyson_combined_cross_far_left_cap_second_le_with_single_pole_masses x ht hab hL GA GB
      hBA hVA hMA hBB hVB hMB cR cL cap z hCapNodes hZNodes hCapA hCapB hRCap hRZ hLCap hLZ hCapSign
      hExtA hExtB hGap hOffA hOffB
    have hs := cap_core_single_pole_scalar_domination hmA hmB hmA (le_add_of_nonneg_right hmB)
      (norm_nonneg ((Fb z)⁻¹)) (norm_nonneg ((Fa cap)⁻¹)) hInvA (by norm_num : (0:ℝ)≤1) (Real.exp_nonneg _) hK hR0K h1K hRAK
    dsimp only [E,Bool.false_eq_true,if_false]
    apply h.trans
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul,mul_one,mA,mB,R0,RA,Fa,Fb,Bool.false_eq_true,if_false,if_true] using hs) hCoeff
  · have h := norm_dyson_combined_cross_far_left_cap_first_le_with_single_pole_masses x ht hab hL GA GB
      hBA hVA hMA hBB hVB hMB cR cL cap z hCapNodes hZNodes hCapA hCapB hRCap hRZ hLCap hLZ
      hExtA hExtB hGap hOffA hOffB
    have hs := cap_core_single_pole_scalar_domination hmA hmB hmA (le_add_of_nonneg_right hmB)
      (norm_nonneg ((Fa z)⁻¹)) (norm_nonneg ((Fb cap)⁻¹)) hInvB (Real.exp_nonneg _) (by norm_num : (0:ℝ)≤1) hK h1K hRBK h1K
    dsimp only [E,if_true]
    apply h.trans
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul,mul_one,mA,mB,RB,Fa,Fb,Bool.false_eq_true,if_false,if_true] using hs) hCoeff

end
end AggarwalHuang
