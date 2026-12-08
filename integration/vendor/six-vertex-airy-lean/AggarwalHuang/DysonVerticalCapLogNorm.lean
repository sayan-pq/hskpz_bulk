import AggarwalHuang.DysonVerticalCapMass
import AggarwalHuang.DysonMorseComplementGradientEnds
import AggarwalHuang.DysonMorseComplementCountCancellation
import AggarwalHuang.LogNormCurveIntegrationByParts
import AggarwalHuang.VerticalGraphEntire
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Logarithmic modulus decreases up a far vertical cap
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 600000

theorem hasDerivAt_log_norm_dyson_vertical {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U : ℝ) {b : ℝ} (hb : 0 < b) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    HasDerivAt (fun r : ℝ => Real.log ‖F (verticalLinePoint U r)‖)
      (b*(dysonHeightMass x U b-t⁻¹)) b := by
  intro F
  let w := verticalLinePoint U b
  have hw : 0 < w.im := by simpa only [w,verticalLinePoint,Complex.add_im,
    Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] using hb
  have hNot (i : Fin n) : w ≠ (x i:ℂ) := by
    intro he
    have h := congrArg Complex.im he
    exact hw.ne' (by simpa only [Complex.ofReal_im] using h)
  have hNZ : F w ≠ 0 := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E w hNot
  have hLine : HasDerivAt (verticalLinePoint U) I b := by
    unfold verticalLinePoint
    simpa only [id_eq,Complex.ofReal_one,one_mul] using
      (((hasDerivAt_id b).ofReal_comp).mul_const I).const_add (U:ℂ)
  have hF : HasDerivAt (fun r : ℝ => F (verticalLinePoint U r)) (I*deriv F w) b := by
    exact ((differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w).hasDerivAt).scomp b hLine
  have hLog := hasDerivAt_log_norm_sub_curve hF (Ne.symm hNZ)
  have hCancel : -(I*deriv F w/(0-F w))=I*finiteDysonPhaseGradient x t E w := by
    rw [deriv_gaussianInverseHeat_eq_mul_deriv_phase_upper x ht E hw,
      deriv_finiteDysonPhase_eq_phaseGradient_upper x ht E hw]
    field_simp [hNZ]
    ring
  have hCoeff : -(I*deriv F w/(0-F w)).re=b*(dysonHeightMass x U b-t⁻¹) := by
    rw [←Complex.neg_re,hCancel,Complex.I_mul_re]
    change -( ((w-(E:ℂ))/(t:ℂ)+∑ i,(w-(x i:ℂ))⁻¹).im )=_
    rw [im_finiteDysonPhase_gradient_eq_mass_defect]
    simp only [w,verticalLinePoint,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,add_zero,neg_zero,zero_add]
    ring
  rw [hCoeff] at hLog
  simpa only [zero_sub,norm_neg] using hLog

theorem antitoneOn_log_norm_dyson_vertical {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U : ℝ) (hAway : ∀ i,U ≠ x i)
    (hMass : ∀ b : ℝ,0 ≤ b → dysonHeightMass x U b ≤ t⁻¹) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    AntitoneOn (fun b : ℝ => Real.log ‖F (verticalLinePoint U b)‖) (Ici 0) := by
  intro F
  have hNZ (b : ℝ) : F (verticalLinePoint U b) ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    apply hAway i
    have h := congrArg Complex.re he
    simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero] using h
  have hPath : Continuous (verticalLinePoint U) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hFCont := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E).continuous.comp hPath
  have hCont : ContinuousOn (fun b : ℝ => Real.log ‖F (verticalLinePoint U b)‖) (Ici 0) :=
    hFCont.norm.continuousOn.log (fun b _ => norm_ne_zero_iff.mpr (hNZ b))
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ)) hCont
    (f' := fun b => b*(dysonHeightMass x U b-t⁻¹))
  · intro b hb
    have hbPos : 0 < b := by simpa only [interior_Ici,mem_Ioi] using hb
    exact (hasDerivAt_log_norm_dyson_vertical x ht E U hbPos).hasDerivWithinAt
  · intro b hb
    have hbPos : 0 < b := by simpa only [interior_Ici,mem_Ioi] using hb
    exact mul_nonpos_of_nonneg_of_nonpos hbPos.le (sub_nonpos.mpr (hMass b hbPos.le))

theorem norm_inv_gaussian_dyson_vertical_cap_le {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U : ℝ) (hAway : ∀ i,U ≠ x i)
    (hMass : ∀ b : ℝ,0 ≤ b → dysonHeightMass x U b ≤ t⁻¹)
    {b h : ℝ} (hb : 0 ≤ b) (hbh : b ≤ h) (hh : 0 < h) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖(F (verticalLinePoint U b))⁻¹‖ ≤
      Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re) := by
  intro F
  have hNZ (r : ℝ) : F (verticalLinePoint U r) ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    apply hAway i
    have hEq := congrArg Complex.re he
    simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero] using hEq
  have hLog := antitoneOn_log_norm_dyson_vertical x ht E U hAway hMass hb hh.le hbh
  have hNorm : ‖F (verticalLinePoint U h)‖ ≤ ‖F (verticalLinePoint U b)‖ :=
    (Real.log_le_log_iff (norm_pos_iff.mpr (hNZ h)) (norm_pos_iff.mpr (hNZ b))).mp hLog
  rw [norm_inv]
  have hInv := (inv_le_inv₀ (norm_pos_iff.mpr (hNZ b)) (norm_pos_iff.mpr (hNZ h))).mpr hNorm
  have hHeight : 0 < (verticalLinePoint U h).im := by
    simpa only [verticalLinePoint,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
      Complex.ofReal_re,zero_add] using hh
  rw [norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E hHeight,←Real.exp_neg] at hInv
  exact hInv

theorem norm_inv_gaussian_dyson_vertical_cap_far_le {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|)
    {b h : ℝ} (hb : 0 ≤ b) (hbh : b ≤ h) (hh : 0 < h) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖(F (verticalLinePoint U b))⁻¹‖ ≤
      Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re) := by
  apply norm_inv_gaussian_dyson_vertical_cap_le x ht E U _ _ hb hbh hh
  · intro i he
    rw [he] at hFar
    have hSqrt := Real.sqrt_nonneg ((n:ℝ)*t)
    linarith only [hFar,hSource i,hSqrt]
  · intro b _
    exact dysonHeightMass_le_inv_time_far_source x ht hSource hFar b

end

end AggarwalHuang
