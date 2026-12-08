import AggarwalHuang.GUECountMeanIntegral
import AggarwalHuang.HermiteDiagonalSemicircle

/-!
# Logarithmic control of the GUE count center in the oscillatory zone
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open scoped Interval

noncomputable section

/-- The finite count mean differs from the classical count by a logarithmic
error up to the positive turning point, away from its Airy window. -/
theorem gueCountGram_trace_semicircle_error {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs : 0 ≤ s) (he : s < 2*Real.sqrt (n:ℝ)) (hA : hermiteWaveAction n s ≤ 1) :
    |(gueCountGram n s).trace-(n:ℝ)*semicircleSurvival (s/Real.sqrt (n:ℝ))| ≤
      (26/Real.pi)*Real.log (2*Real.sqrt (n:ℝ)/(2*Real.sqrt (n:ℝ)-s)) := by
  let N := (n:ℝ)
  let R := 2*Real.sqrt N
  let C (x : ℝ) := Real.sqrt (N-x^2/4)/Real.pi
  let D (x : ℝ) := gaussianPDFReal 0 1 x*gaussianHermiteKernel n x x
  let G (x : ℝ) := (26/Real.pi)/(R-x)
  have hN : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hR : 0 < R := by unfold R N; positivity
  have hP (x : ℝ) (hx : x ∈ Icc 0 s) : 0 < hermiteWaveFrequencySq n x := by
    have h := pow_le_pow_left₀ hx.1 (hx.2.trans he.le) 2
    rw [mul_pow,Real.sq_sqrt hN.le] at h
    unfold hermiteWaveFrequencySq
    nlinarith only [h]
  have hA' (x : ℝ) (hx : x ∈ Icc 0 s) : hermiteWaveAction n x ≤ 1 := by
    refine le_trans ?_ hA
    have hp₀ := hP x hx
    have hp₁ := hP s ⟨hs,le_rfl⟩
    have hp : hermiteWaveFrequencySq n s ≤ hermiteWaveFrequencySq n x := by
      have h := pow_le_pow_left₀ hx.1 hx.2 2
      unfold hermiteWaveFrequencySq
      linarith only [h]
    unfold hermiteWaveAction
    have hD₀ : 0 < 8*hermiteWaveFrequencySq n s*Real.sqrt (hermiteWaveFrequencySq n s) := by positivity
    have hD₁ := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8))
      (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg _) (by positivity)
    exact div_le_div₀ hs hx.2 hD₀ hD₁
  have hC : Continuous C := by unfold C; fun_prop
  have hD : Continuous D := by
    unfold D
    have hPdf : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
    apply hPdf.mul
    unfold gaussianHermiteKernel
    apply continuous_finsetSum
    intro i _
    exact ((realHermite i.val).continuous.div_const _).mul ((realHermite i.val).continuous.div_const _)
  have hCi := hC.intervalIntegrable (μ := volume) 0 s
  have hDi := hD.intervalIntegrable (μ := volume) 0 s
  have hGi : IntervalIntegrable G volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun x hx => sub_ne_zero.mpr (hx.2.trans_lt he).ne')
  have hCD (x : ℝ) (hx : x ∈ Icc 0 s) : |C x-D x| ≤ G x := by
    have h := gaussianHermiteKernel_diag_semicircle_error n hn hx.1 (hx.2.trans_lt he) (hA' x hx)
    change |Real.pi*D x-Real.sqrt (N-x^2/4)| ≤ 26/(R-x) at h
    have hSub : C x-D x = -(Real.pi*D x-Real.sqrt (N-x^2/4))/Real.pi := by
      unfold C
      field_simp [Real.pi_ne_zero]
      ring
    rw [hSub]
    rw [abs_div,abs_neg,abs_of_nonneg Real.pi_pos.le]
    exact (div_le_div_of_nonneg_right h Real.pi_pos.le).trans_eq (by unfold G; rw [div_div,div_div,mul_comm])
  have hTrace := gueCountGram_trace_sub_eq_integral_diag n hs
  rw [gueCountGram_trace_zero] at hTrace
  have hEq : (gueCountGram n s).trace-N*semicircleSurvival (s/Real.sqrt N) =
      ∫ x in 0..s, C x-D x := by
    rw [mul_semicircleSurvival_eq_sub_integral hn s,intervalIntegral.integral_sub hCi hDi]
    change (gueCountGram n s).trace-(N/2 - ∫ x in 0..s, C x) =
      (∫ x in 0..s, C x) - ∫ x in 0..s, D x
    change N/2-(gueCountGram n s).trace = ∫ x in 0..s, D x at hTrace
    linarith only [hTrace]
  rw [hEq]
  refine (intervalIntegral.abs_integral_le_integral_abs hs).trans
    ((intervalIntegral.integral_mono_on hs (hCi.sub hDi).abs hGi hCD).trans_eq ?_)
  have hRi : 0 < R-s := sub_pos.mpr he
  unfold G
  simp_rw [div_eq_mul_inv (26/Real.pi)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left,sub_zero,
    integral_inv_of_pos hRi hR]

end
end AggarwalHuang
