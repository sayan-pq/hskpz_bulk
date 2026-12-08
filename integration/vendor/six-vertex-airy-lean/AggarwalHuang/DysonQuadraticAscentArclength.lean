import AggarwalHuang.DysonMorseComplementGradientInfinity
import AggarwalHuang.DysonRadialPhaseBranch
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Actual quadratic ascents have integrable inverse-Gaussian arclength -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem dyson_quadratic_ascent_derivative_identity {n : ℕ} (x : Fin n → ℝ)
    {t κ : ℝ} (ht : 0 < t) (E : ℝ) (offset : ℂ) (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t E x (S r)=offset+((κ*r^2/2:ℝ):ℂ)) (r : ℝ) :
    deriv S r*finiteDysonPhaseGradient x t E (S r)=((κ*r:ℝ):ℂ) := by
  have hSlit (i : Fin n) : S r-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using (hUpper r).ne'))
  have hComp := (hasDerivAt_finiteDysonPhase x ht E (S r) hSlit).scomp r (hDiff r).hasDerivAt
  have hReal : HasDerivAt (fun q : ℝ => κ*q^2/2) (κ*r) r := by
    convert (((hasDerivAt_id r).pow 2).const_mul κ).div_const 2 using 1
    · rfl
    · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
      ring
  have hPoly := hReal.ofReal_comp.const_add offset
  have hEq : (fun q => finiteDysonPhase t E x (S q))=(fun q => offset+((κ*q^2/2:ℝ):ℂ)) := funext hPhase
  have h := hComp.unique (hPoly.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun q => congrFun hEq q)))
  simpa only [finiteDysonPhaseGradient,Complex.real_smul,smul_eq_mul] using h

theorem exists_dyson_quadratic_ascent_linear_velocity_bound {n : ℕ} (x : Fin n → ℝ)
    {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (E : ℝ) (offset : ℂ) (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t E x (S r)=offset+((κ*r^2/2:ℝ):ℂ)) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ r,‖deriv S r‖ ≤ C*(1+|r|) := by
  obtain ⟨R,hR,hGrad⟩ := exists_large_norm_phaseGradient_lower_bound x ht E
  let L := max R (2*t)
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) L).image
    (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous).isBounded.exists_norm_le
  let A := Real.sqrt (2*(|M|+|offset.re|+1)/κ)+1
  have hA : 0 < A := by dsimp [A];positivity
  have hTail (r : ℝ) (hr : A ≤ |r|) : ‖deriv S r‖ ≤ κ*|r| := by
    have hSq : 2*(|M|+|offset.re|+1)/κ ≤ r^2 := by
      have hRoot := Real.sq_sqrt (show 0 ≤ 2*(|M|+|offset.re|+1)/κ by positivity)
      have hAbs : 0 ≤ |r| := abs_nonneg r
      have hRootNon := Real.sqrt_nonneg (2*(|M|+|offset.re|+1)/κ)
      dsimp only [A] at hr
      nlinarith [sq_abs r]
    have hPhaseLarge : M+1 ≤ offset.re+κ*r^2/2 := by
      have hMul := (div_le_iff₀ hκ).mp hSq
      nlinarith only [hMul,le_abs_self M,neg_abs_le offset.re]
    have hEscape : L ≤ ‖S r‖ := by
      by_contra h
      have hMem : S r ∈ Metric.closedBall (0:ℂ) L := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using (le_of_not_ge h)
      have hBound := hM (F (S r)) (mem_image_of_mem F hMem)
      have hNorm : ‖F (S r)‖=Real.exp (offset.re+κ*r^2/2) := by
        rw [show F=gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E from rfl,
          norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E (hUpper r),hPhase r]
        simp only [Complex.add_re,Complex.ofReal_re]
      rw [hNorm] at hBound
      have hExp := Real.add_one_le_exp (offset.re+κ*r^2/2)
      linarith only [hBound,hExp,hPhaseLarge]
    have hG : 1 ≤ ‖finiteDysonPhaseGradient x t E (S r)‖ := by
      have h := hGrad (S r) ((le_max_left _ _).trans hEscape)
      have hL : 2*t ≤ ‖S r‖ := (le_max_right _ _).trans hEscape
      exact (one_le_div (by positivity : 0 < 2*t)).mpr hL |>.trans h
    have hNorm := congrArg norm (dyson_quadratic_ascent_derivative_identity x ht E offset S hDiff hUpper hPhase r)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hκ] at hNorm
    nlinarith only [hG,hNorm,norm_nonneg (deriv S r)]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hDeriv.continuousOn (s := Icc (-A) A)
  refine ⟨max (max B 0) κ,le_trans (le_max_right B 0) (le_max_left _ _),fun r => ?_⟩
  by_cases hr : A ≤ |r|
  · exact (hTail r hr).trans (by
      have hC : κ ≤ max (max B 0) κ := le_max_right _ _
      nlinarith only [hC,abs_nonneg r,hκ])
  · have hr' : r ∈ Icc (-A) A := by
      have h := abs_lt.mp (lt_of_not_ge hr)
      exact ⟨h.1.le,h.2.le⟩
    have hb := hB r hr'
    have hC : B ≤ max (max B 0) κ := (le_max_left B 0).trans (le_max_left _ _)
    have hCnon : 0 ≤ max (max B 0) κ := (le_max_right B 0).trans (le_max_left _ _)
    nlinarith only [hb,hC,hCnon,abs_nonneg r]

theorem integrable_dyson_quadratic_ascent_inverseGaussian_arclength {n : ℕ} (x : Fin n → ℝ)
    {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (E : ℝ) (offset : ℂ) (S : ℝ → ℂ)
    (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t E x (S r)=offset+((κ*r^2/2:ℝ):ℂ)) :
    Integrable (fun r => ‖deriv S r‖*‖(gaussianInverseHeatIntegrand
      (dysonStartingPolynomial x) t E (S r))⁻¹‖) := by
  obtain ⟨C,hC,hBound⟩ := exists_dyson_quadratic_ascent_linear_velocity_bound x ht hκ E offset S hDiff hDeriv hUpper hPhase
  have hG : Integrable (fun r : ℝ => (1+|r|)*Real.exp (-(κ/2)*r^2)) := by
    have hOne := integrable_exp_neg_mul_sq (show 0 < κ/2 by positivity)
    have hPow := integrable_rpow_mul_exp_neg_mul_sq (show 0 < κ/2 by positivity) (s := 1) (by norm_num)
    have hAbs : Integrable (fun r : ℝ => |r| *Real.exp (-(κ/2)*r^2)) := by
      simpa only [Real.rpow_one,Real.norm_eq_abs,abs_mul,abs_abs,abs_of_pos (Real.exp_pos _)] using hPow.norm
    simpa only [add_mul,one_mul,Pi.add_def] using hOne.add hAbs
  have hExact (r : ℝ) : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S r))⁻¹‖=
      Real.exp (-offset.re)*Real.exp (-(κ/2)*r^2) := by
    rw [norm_inv,norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E (hUpper r),hPhase r]
    simp only [Complex.add_re,Complex.ofReal_re]
    rw [←Real.exp_neg,←Real.exp_add]
    congr 1
    ring
  have hMeas : AEStronglyMeasurable (fun r => ‖deriv S r‖*‖(gaussianInverseHeatIntegrand
      (dysonStartingPolynomial x) t E (S r))⁻¹‖) := by
    simp only [hExact]
    exact (hDeriv.norm.mul (continuous_const.mul (by fun_prop))).aestronglyMeasurable
  apply ((hG.const_mul (C*Real.exp (-offset.re)))).mono' hMeas
  filter_upwards [] with r
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hExact]
  calc
    ‖deriv S r‖*(Real.exp (-offset.re)*Real.exp (-(κ/2)*r^2)) ≤
        (C*(1+|r|))*(Real.exp (-offset.re)*Real.exp (-(κ/2)*r^2)) :=
      mul_le_mul_of_nonneg_right (hBound r) (by positivity)
    _ = C*Real.exp (-offset.re)*((1+|r|)*Real.exp (-(κ/2)*r^2)) := by ring

end
end AggarwalHuang
