import AggarwalHuang.GUECountKernelIntegrals
import AggarwalHuang.HermiteChristoffelDarboux
import AggarwalHuang.SemicircleQuantiles

/-!
# Exact centered integral identities for the Hermite and semicircle counts
-/

namespace AggarwalHuang

open Polynomial Set MeasureTheory ProbabilityTheory Matrix
open scoped Interval ENNReal

noncomputable section

theorem eval_realHermite_neg (n : ℕ) (x : ℝ) :
    (realHermite n).eval (-x) = (-1:ℝ)^n*(realHermite n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [realHermite,Polynomial.hermite_zero]
  | one => simp [realHermite]
  | more n ih₀ ih₁ =>
    rw [eval_realHermite_twoStep,ih₀,ih₁,eval_realHermite_twoStep]
    simp only [pow_succ]
    ring

private theorem gaussianHermite_neg (n : ℕ) (x : ℝ) :
    gaussianHermite n (-x) = (-1:ℝ)^n*gaussianHermite n x := by
  rw [gaussianHermite,eval_realHermite_neg,gaussianHermite,mul_div_assoc]

theorem gaussianHermiteKernel_diag_neg (n : ℕ) (x : ℝ) :
    gaussianHermiteKernel n (-x) (-x) = gaussianHermiteKernel n x x := by
  unfold gaussianHermiteKernel
  apply Finset.sum_congr rfl
  intro j _
  rw [gaussianHermite_neg, mul_mul_mul_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

private theorem integrable_gaussianHermiteKernel_diag (n : ℕ) :
    Integrable (fun x => gaussianHermiteKernel n x x) (gaussianReal 0 1) :=
  integrable_finsetSum _ fun j _ => integrable_gaussianHermite_mul j.val j.val

private theorem integral_gaussianHermiteKernel_diag (n : ℕ) :
    (∫ x, gaussianHermiteKernel n x x ∂gaussianReal 0 1) = (n:ℝ) := by
  unfold gaussianHermiteKernel
  rw [integral_finsetSum _ (fun j _ => integrable_gaussianHermite_mul j.val j.val)]
  simp [integral_gaussianHermite_mul]

/-- Symmetry puts the expected count at the origin at exactly half size. -/
theorem gueCountGram_trace_zero (n : ℕ) :
    (gueCountGram n 0).trace = (n:ℝ)/2 := by
  let μ := gaussianReal 0 1
  let K (x : ℝ) := gaussianHermiteKernel n x x
  have hI : Integrable K μ := integrable_gaussianHermiteKernel_diag n
  letI : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hMap : (μ.restrict (Iio 0)).map Neg.neg = μ.restrict (Ioi 0) := by
    have hPre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
    rw [← hPre,← Measure.restrict_map measurable_neg measurableSet_Ioi]
    simp [μ, gaussianReal_map_neg]
  have hK : AEStronglyMeasurable K (μ.restrict (Ioi 0)) := hI.restrict.aestronglyMeasurable
  have hEq : (∫ x in Ioi 0, K x ∂μ) = ∫ x in Iic 0, K x ∂μ := by
    rw [← restrict_Iio_eq_restrict_Iic,← hMap,integral_map measurable_neg.aemeasurable
      (by rwa [hMap])]
    simp_rw [K,gaussianHermiteKernel_diag_neg]
  rw [gueCountGram_trace_eq_integralKernel_diag]
  have hAdd := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hI
  rw [compl_Ioi,← hEq,show (∫ x, K x ∂μ) = (n:ℝ) from integral_gaussianHermiteKernel_diag n] at hAdd
  change (∫ x in Ioi 0, K x ∂μ) = _
  linarith only [hAdd]

/-- Difference of the shifted finite counts as a Lebesgue integral. -/
theorem gueCountGram_trace_sub_eq_integral_diag (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (gueCountGram n a).trace-(gueCountGram n b).trace =
      ∫ x in a..b, gaussianPDFReal 0 1 x*gaussianHermiteKernel n x x := by
  let μ := gaussianReal 0 1
  let K (x : ℝ) := gaussianHermiteKernel n x x
  have hI : Integrable K μ := integrable_gaussianHermiteKernel_diag n
  have hD : Ioi a \ Ioi b = Ioc a b := by ext x; simp
  have hDiff := (setIntegral_sdiff (μ := μ) measurableSet_Ioi (hI.restrict (s := Ioi a)) (Ioi_subset_Ioi hab)).symm
  rw [hD] at hDiff
  rw [gueCountGram_trace_eq_integralKernel_diag,gueCountGram_trace_eq_integralKernel_diag,
    intervalIntegral.integral_of_le hab]
  change (∫ x in Ioi a, K x ∂μ)-(∫ x in Ioi b, K x ∂μ) = _
  rw [hDiff]
  unfold μ
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  have h := setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume)
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) K
    (measurableSet_Ioc (a := a) (b := b))
  simpa only [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul,K] using h

/-- Center both the standard GUE count and the unscaled semicircle count at zero. -/
theorem mul_semicircleSurvival_eq_sub_integral {n : ℕ} (hn : 0 < n) (s : ℝ) :
    (n:ℝ)*semicircleSurvival (s/Real.sqrt (n:ℝ)) =
      (n:ℝ)/2-∫ x in 0..s, Real.sqrt ((n:ℝ)-x^2/4)/Real.pi := by
  let R := Real.sqrt (n:ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < R := Real.sqrt_pos.2 hn'
  have hRs : R^2 = (n:ℝ) := Real.sq_sqrt hn'.le
  have hC : Continuous semicircleRoot := by unfold semicircleRoot; fun_prop
  have hSplit := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ := volume) 0 (s/R)) (hC.intervalIntegrable (μ := volume) (s/R) 2)
  have hZero := semicircleSurvival_zero
  unfold semicircleSurvival at hZero ⊢
  have hEq : (∫ u in 0..s/R, semicircleRoot u) =
      R⁻¹*(∫ x in 0..s, semicircleRoot (R⁻¹*x)) := by
    simpa only [mul_zero,smul_eq_mul,div_eq_inv_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := s) semicircleRoot R⁻¹).symm
  have hDensity (x : ℝ) : R⁻¹*semicircleRoot (R⁻¹*x) =
      (2/(n:ℝ))*Real.sqrt ((n:ℝ)-x^2/4) := by
    have hRad : 4-(R⁻¹*x)^2 = (2/R)^2*((n:ℝ)-x^2/4) := by
      field_simp [hR.ne']
      nlinarith only [hRs]
    unfold semicircleRoot
    rw [hRad,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    have hnR : R⁻¹*(2/R) = 2/(n:ℝ) := by
      rw [← hRs]
      field_simp [hR.ne']
    rw [← mul_assoc,hnR]
  rw [← intervalIntegral.integral_const_mul] at hEq
  simp_rw [hDensity,intervalIntegral.integral_const_mul] at hEq
  rw [← hSplit,hEq,(div_eq_iff (by positivity : 2*Real.pi ≠ 0))] at hZero
  let I := ∫ x in 0..s, Real.sqrt ((n:ℝ)-x^2/4)
  let J := ∫ x in s/R..2, semicircleRoot x
  have hSum : (2/(n:ℝ))*I+J = Real.pi := by
    change (2/(n:ℝ))*I+J = (1/2:ℝ)*(2*Real.pi) at hZero
    linarith only [hZero]
  rw [intervalIntegral.integral_div]
  change (n:ℝ)*(J/(2*Real.pi)) = (n:ℝ)/2-I/Real.pi
  field_simp [Real.pi_ne_zero,hn'.ne'] at hSum ⊢
  nlinarith only [hSum]

end
end AggarwalHuang
