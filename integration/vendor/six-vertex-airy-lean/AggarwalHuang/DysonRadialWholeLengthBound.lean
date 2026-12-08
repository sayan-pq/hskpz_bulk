import AggarwalHuang.DysonMorseComplementGradientInfinity
import AggarwalHuang.RadialFarCountTransfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Whole radial ascent derivative and length bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

theorem tendsto_inv_deriv_phase_quadratic_ascent_cobounded_zero
    {n : ℕ} (x : Fin n → ℝ) {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ)
    (E : ℝ) (offset : ℂ) (S : ℝ → ℂ) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t E x (S r)=offset+((κ*r^2/2:ℝ):ℂ)) :
    Tendsto (fun r => (deriv (finiteDysonPhase t E x) (S r))⁻¹)
      (Bornology.cobounded ℝ) (𝓝 0) := by
  have hSq : Tendsto (fun r : ℝ => r^2) (Bornology.cobounded ℝ) atTop := by
    simpa only [Function.comp_def,Real.norm_eq_abs,sq_abs] using
      (tendsto_pow_atTop (α:=ℝ) (show (2:ℕ) ≠ 0 by decide)).comp
        (tendsto_norm_cobounded_atTop (E:=ℝ))
  have hRe : Tendsto (fun r : ℝ => offset.re+κ*r^2/2) (Bornology.cobounded ℝ) atTop := by
    convert tendsto_atTop_add_const_left (Bornology.cobounded ℝ) offset.re
      (hSq.const_mul_atTop (show 0 < κ/2 by positivity)) using 1
    ext r
    ring
  have hImage : Tendsto
      (fun r => ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (S r)‖)
      (Bornology.cobounded ℝ) atTop := by
    have h := Real.tendsto_exp_atTop.comp hRe
    convert h using 1
    ext r
    rw [norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E (hUpper r),hPhase]
    simp only [Complex.add_re,Complex.ofReal_re,Function.comp_def]
  have hEscape := tendsto_norm_atTop_iff_cobounded.mp
    (tendsto_norm_atTop_of_continuous_image_norm_atTop
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E)
      (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous S hImage)
  have h := (tendsto_inv_phaseGradient_cobounded_zero x ht E).comp hEscape
  have hEq (r : ℝ) : deriv (finiteDysonPhase t E x) (S r)=finiteDysonPhaseGradient x t E (S r) := by
    have hSlit (i : Fin n) : S r-(x i:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using (hUpper r).ne'))
    exact (hasDerivAt_finiteDysonPhase x ht E (S r) hSlit).deriv
  simpa only [hEq,Function.comp_def] using h

theorem exists_quadratic_ascent_deriv_linear_bound
    {n : ℕ} (x : Fin n → ℝ) {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ)
    (E : ℝ) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDerivCont : Continuous (deriv S)) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t E x (S r)=offset+((κ*r^2/2:ℝ):ℂ)) :
    ∃ C : ℝ,0 < C ∧ ∀ r,‖deriv S r‖ ≤ C*(1+|r|) := by
  have hLimit := tendsto_inv_deriv_phase_quadratic_ascent_cobounded_zero x ht hκ E offset S hUpper hPhase
  have hTail : ∀ᶠ r in Bornology.cobounded ℝ,
      ‖(deriv (finiteDysonPhase t E x) (S r))⁻¹‖ ≤ 1 := by
    have hNorm : Tendsto (fun r => ‖(deriv (finiteDysonPhase t E x) (S r))⁻¹‖)
        (Bornology.cobounded ℝ) (𝓝 (0:ℝ)) := by
      simpa only [norm_zero] using hLimit.norm
    have h := hNorm.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [h] with r hr
    exact hr.le
  obtain ⟨R₀,_,hR₀⟩ := (Filter.hasBasis_cobounded_norm (E:=ℝ)).mem_iff.mp hTail
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_right _ _)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hDerivCont.continuousOn : ContinuousOn (deriv S) (Icc (-R) R))
  let C := max (max B κ) 1
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_right _ _)
  have hBC : B ≤ C := (le_max_left B κ).trans (le_max_left _ _)
  have hκC : κ ≤ C := (le_max_right B κ).trans (le_max_left _ _)
  refine ⟨C,hC,fun r => ?_⟩
  by_cases hr : |r| ≤ R
  · have hrI : r ∈ Icc (-R) R := (abs_le.mp hr)
    exact (hB r hrI).trans (hBC.trans (by nlinarith only [hC,abs_nonneg r]))
  · have hrR : R < |r| := lt_of_not_ge hr
    have hr₀ : r ≠ 0 := by intro he;subst r;simp only [abs_zero] at hrR;linarith only [hR,hrR]
    have hInv := hR₀ (show R₀ ≤ ‖r‖ by
      simpa only [Real.norm_eq_abs] using (le_max_left R₀ 1).trans hrR.le)
    rw [deriv_quadratic_ascent_eq_inverse_phase x ht hκ E offset S hDiff hUpper hPhase hr₀,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hκ]
    have hMul := mul_le_mul_of_nonneg_left hInv (mul_nonneg hκ.le (abs_nonneg r))
    have hScale := mul_le_mul_of_nonneg_right hκC (abs_nonneg r)
    nlinarith only [hMul,hScale,hC,abs_nonneg r]

theorem integral_one_add_abs_symmetric {T : ℝ} (hT : 0 ≤ T) :
    (∫ r in Icc (-T) T,(1+|r|:ℝ))=2*T+T^2 := by
  have hI : ∀ a b : ℝ,IntervalIntegrable (fun r : ℝ => |r|) volume a b :=
    fun _ _ => continuous_abs.intervalIntegrable _ _
  have hNeg : (∫ r in (-T)..0,|r|)=(∫ r in (-T)..0,-r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (neg_nonpos.mpr hT)] at hr
    exact abs_of_nonpos hr.2
  have hPos : (∫ r in (0:ℝ)..T,|r|)=(∫ r in (0:ℝ)..T,r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hT] at hr
    exact abs_of_nonneg hr.1
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith only [hT] : -T ≤ T),
    intervalIntegral.integral_add (intervalIntegrable_const) (hI (-T) T)]
  rw [←intervalIntegral.integral_add_adjacent_intervals (hI (-T) 0) (hI 0 T),hNeg,hPos,
    intervalIntegral.integral_neg,integral_id,integral_id,intervalIntegral.integral_const]
  simp only [sub_neg_eq_add,smul_eq_mul,zero_pow (by norm_num : (2:ℕ) ≠ 0),neg_sq]
  ring

theorem exists_quadratic_ascent_whole_deriv_length_bound
    {n : ℕ} (x : Fin n → ℝ) {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ)
    (E : ℝ) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDerivCont : Continuous (deriv S)) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t E x (S r)=offset+((κ*r^2/2:ℝ):ℂ)) :
    ∃ C : ℝ,0 < C ∧ (∀ r,‖deriv S r‖ ≤ C*(1+|r|)) ∧
      ∀ T : ℝ,0 ≤ T → IntegrableOn (deriv S) (Icc (-T) T) ∧
        (∫ r in Icc (-T) T,‖deriv S r‖) ≤ C*(2*T+T^2) := by
  obtain ⟨C,hC,hBound⟩ := exists_quadratic_ascent_deriv_linear_bound x ht hκ E offset S hDiff hDerivCont hUpper hPhase
  refine ⟨C,hC,hBound,fun T hT => ?_⟩
  have hI : IntegrableOn (deriv S) (Icc (-T) T) :=
    hDerivCont.continuousOn.integrableOn_compact isCompact_Icc
  have hMajor : IntegrableOn (fun r : ℝ => C*(1+|r|)) (Icc (-T) T) :=
    (continuous_const.mul (continuous_const.add continuous_abs)).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ r in Icc (-T) T,C*(1+|r|) := integral_mono_ae hI.norm hMajor (ae_of_all _ hBound)
    _ = C*(2*T+T^2) := by rw [integral_const_mul,integral_one_add_abs_symmetric hT]

theorem exists_dyson_radial_whole_deriv_length_bound
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (_hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDerivCont : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im) (_hS0 : S 0=stieltjesSpectralPoint u v)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) :
    ∃ C : ℝ,0 < C ∧ (∀ r,‖deriv S r‖ ≤ C*(1+|r|)) ∧
      ∀ T : ℝ,0 ≤ T → IntegrableOn (deriv S) (Icc (-T) T) ∧
        (∫ r in Icc (-T) T,‖deriv S r‖) ≤ C*(2*T+T^2) := by
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  exact exists_quadratic_ascent_whole_deriv_length_bound x ht hκ
    (dysonGraphEdge t x u v) _ S hDiff hDerivCont hUpper hPhase

end
end AggarwalHuang
