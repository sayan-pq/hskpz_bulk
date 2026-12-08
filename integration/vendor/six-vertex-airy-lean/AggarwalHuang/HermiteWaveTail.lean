import AggarwalHuang.HermiteWaveEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrated Hermite wave bounds from the oscillator equation
-/

namespace AggarwalHuang

open Filter Set MeasureTheory Polynomial ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

private def wavePolynomial (n : ℕ) : Polynomial ℝ :=
  C (Real.sqrt (n.factorial:ℝ))⁻¹*realHermite n

private def waveDerivativePolynomial (n : ℕ) : Polynomial ℝ :=
  C (Real.sqrt (n.factorial:ℝ))⁻¹*((realHermite n).derivative-C (1/2)*X*realHermite n)

private def frequencyPolynomial (n : ℕ) : Polynomial ℝ :=
  C ((n:ℝ)+1/2)-C (1/4)*X^2

private theorem hermiteWave_eq_wavePolynomial (n : ℕ) (x : ℝ) :
    hermiteWave n x = hermiteWaveScale x*(wavePolynomial n).eval x := by
  simp only [hermiteWave,gaussianHermite,wavePolynomial,eval_mul,eval_C]
  ring

private theorem deriv_hermiteWave_eq_wavePolynomial (n : ℕ) (x : ℝ) :
    deriv (hermiteWave n) x = hermiteWaveScale x*(waveDerivativePolynomial n).eval x := by
  rw [(hasDerivAt_hermiteWave n x).deriv]
  simp only [waveDerivativePolynomial,eval_mul,eval_C,eval_sub,eval_X]
  ring

private theorem eval_frequencyPolynomial (n : ℕ) (x : ℝ) :
    (frequencyPolynomial n).eval x = hermiteWaveFrequencySq n x := by
  simp only [frequencyPolynomial,hermiteWaveFrequencySq,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
  ring

private theorem integrable_pdf_mul_polynomial (p : Polynomial ℝ) :
    Integrable (fun x => gaussianPDFReal 0 1 x*p.eval x) volume := by
  have h := integrable_eval_gaussian p
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at h
  have hM := (integrable_withDensity_iff_integrable_smul' (μ := volume)
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp h
  simpa only [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using hM

theorem integrable_sq_hermiteWave (n : ℕ) :
    Integrable (fun x => hermiteWave n x ^ 2) volume := by
  convert integrable_pdf_mul_polynomial (wavePolynomial n ^ 2) using 1
  funext x
  rw [hermiteWave_eq_wavePolynomial,mul_pow,hermiteWaveScale_sq,eval_pow]

theorem integrable_sq_deriv_hermiteWave (n : ℕ) :
    Integrable (fun x => (deriv (hermiteWave n) x)^2) volume := by
  convert integrable_pdf_mul_polynomial (waveDerivativePolynomial n ^ 2) using 1
  funext x
  rw [deriv_hermiteWave_eq_wavePolynomial,mul_pow,hermiteWaveScale_sq,eval_pow]

private theorem integrable_frequency_mul_sq_hermiteWave (n : ℕ) :
    Integrable (fun x => hermiteWaveFrequencySq n x * hermiteWave n x ^ 2) volume := by
  convert integrable_pdf_mul_polynomial (frequencyPolynomial n * wavePolynomial n ^ 2) using 1
  funext x
  rw [hermiteWave_eq_wavePolynomial,mul_pow,hermiteWaveScale_sq,eval_mul,eval_pow,eval_frequencyPolynomial]
  ring

private theorem tendsto_pdf_mul_polynomial (p : Polynomial ℝ) :
    Tendsto (fun x => gaussianPDFReal 0 1 x*p.eval x) atTop (𝓝 0) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [show (fun x => (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-x^2/2) * p.eval x) =
      (fun x => (Real.sqrt (2*Real.pi))⁻¹ * ∑ k ∈ Finset.range (p.natDegree+1),
        p.coeff k * (x^k*Real.exp (-x^2/2))) by
    funext x
    rw [eval_eq_sum_range,mul_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring]
  suffices h : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range (p.natDegree+1),
      p.coeff k * (x^k*Real.exp (-x^2/2))) atTop (𝓝 0) by
    simpa only [mul_zero] using h.const_mul (Real.sqrt (2*Real.pi))⁻¹
  have hTerm (k : ℕ) : Tendsto (fun x : ℝ => x^k*Real.exp (-x^2/2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k:ℝ)/2) (1/2) (by norm_num)).comp
      (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    change (x^2)^((k:ℝ)/2)*Real.exp (-(1/2)*(x^2)) = x^k*Real.exp (-x^2/2)
    rw [← Real.rpow_natCast_mul hx,show (↑(2:ℕ):ℝ)*((k:ℝ)/2) = (k:ℝ) by push_cast; ring,
      Real.rpow_natCast]
    congr 1
    ring
  have hSum := tendsto_finsetSum (Finset.range (p.natDegree+1))
    (f := fun k (x : ℝ) => p.coeff k * (x^k*Real.exp (-x^2/2)))
    (a := fun _ => (0:ℝ)) (fun k _ => by simpa only [mul_zero] using (hTerm k).const_mul (p.coeff k))
  simpa using hSum

/-- The uncorrected oscillator energy has a one-signed derivative for
positive positions. Its exact integral controls the exterior wave mass. -/
def hermiteWaveRawEnergy (n : ℕ) (x : ℝ) : ℝ :=
  (deriv (hermiteWave n) x)^2+hermiteWaveFrequencySq n x*hermiteWave n x^2

theorem hasDerivAt_hermiteWaveRawEnergy (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteWaveRawEnergy n) (-x/2*hermiteWave n x^2) x := by
  have hp := (hasDerivAt_const x ((n:ℝ)+1/2)).sub (((hasDerivAt_id x).pow 2).div_const 4)
  have hp' : HasDerivAt (hermiteWaveFrequencySq n) (-x/2) x := by
    convert hp using 1
    · rfl
    · simp only [id_eq]
      ring
  have hd := hasDerivAt_hermiteWave_deriv n x
  have hv : HasDerivAt (hermiteWave n) (deriv (hermiteWave n) x) x := by
    rw [(hasDerivAt_hermiteWave n x).deriv]
    exact hasDerivAt_hermiteWave n x
  convert (hd.pow 2).add (hp'.mul (hv.pow 2)) using 1
  · rfl
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,hermiteWaveFrequencySq]
  ring

theorem hermiteWaveRawEnergy_tendsto_zero (n : ℕ) :
    Tendsto (hermiteWaveRawEnergy n) atTop (𝓝 0) := by
  have h := tendsto_pdf_mul_polynomial
    (waveDerivativePolynomial n ^ 2 + frequencyPolynomial n * wavePolynomial n ^ 2)
  refine h.congr fun x => ?_
  simp only [hermiteWaveRawEnergy,eval_add,eval_pow,eval_mul,eval_frequencyPolynomial,
    hermiteWave_eq_wavePolynomial,deriv_hermiteWave_eq_wavePolynomial,mul_pow,hermiteWaveScale_sq]
  ring

theorem integral_Ioi_hermiteWave_weighted_sq (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in Ioi s, (x/2)*hermiteWave n x^2) = hermiteWaveRawEnergy n s := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos'
    (fun x (_ : x ∈ Ici s) => hasDerivAt_hermiteWaveRawEnergy n x)
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (by
      have hx' : 0 ≤ x := hs.trans (le_of_lt hx)
      linarith only [hx']) (sq_nonneg _))
    (hermiteWaveRawEnergy_tendsto_zero n)
  simp only [neg_div,neg_mul,integral_neg,zero_sub,neg_inj] at h
  exact h

/-- The exterior (L^2) norm follows from the interior energy, with no
separate estimate at the turning point or in the forbidden region. -/
theorem integral_Ioi_hermiteWave_sq_le (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x in Ioi s, hermiteWave n x ^ 2) ≤ 2*hermiteWaveRawEnergy n s/s := by
  have hInt : Integrable (fun x => x/2*hermiteWave n x^2) volume := by
    convert integrable_pdf_mul_polynomial (C (1/2)*X*wavePolynomial n ^ 2) using 1
    funext x
    rw [hermiteWave_eq_wavePolynomial,mul_pow,hermiteWaveScale_sq,eval_mul,eval_mul,eval_C,eval_X,eval_pow]
    ring
  have hMono := setIntegral_mono_on ((integrable_sq_hermiteWave n).const_mul (s/2)).restrict
    hInt.restrict (measurableSet_Ioi (a := s)) (fun x hx => mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_of_lt hx) (by norm_num)) (sq_nonneg (hermiteWave n x)))
  rw [integral_const_mul,integral_Ioi_hermiteWave_weighted_sq n hs.le] at hMono
  apply (le_div_iff₀ hs).mpr
  linarith only [hMono]

private theorem hasDerivAt_hermiteWave_mul_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => hermiteWave n y*deriv (hermiteWave n) y)
      ((deriv (hermiteWave n) x)^2-hermiteWaveFrequencySq n x * hermiteWave n x^2) x := by
  have hv : HasDerivAt (hermiteWave n) (deriv (hermiteWave n) x) x := by
    rw [(hasDerivAt_hermiteWave n x).deriv]
    exact hasDerivAt_hermiteWave n x
  convert hv.mul (hasDerivAt_hermiteWave_deriv n x) using 1
  simp only [hermiteWaveFrequencySq]
  ring

private theorem hermiteWave_mul_deriv_eq_pdf (n : ℕ) (x : ℝ) :
    hermiteWave n x*deriv (hermiteWave n) x =
      gaussianPDFReal 0 1 x*(wavePolynomial n*waveDerivativePolynomial n).eval x := by
  simp only [hermiteWave_eq_wavePolynomial,deriv_hermiteWave_eq_wavePolynomial,eval_mul,
    ← hermiteWaveScale_sq]
  ring

theorem integral_sq_deriv_hermiteWave_eq (n : ℕ) :
    (∫ x, (deriv (hermiteWave n) x)^2) =
      ∫ x, hermiteWaveFrequencySq n x * hermiteWave n x^2 := by
  have hL := integrable_sq_deriv_hermiteWave n
  have hR := integrable_frequency_mul_sq_hermiteWave n
  have hB : Integrable (fun x => hermiteWave n x*deriv (hermiteWave n) x) volume := by
    simp_rw [hermiteWave_mul_deriv_eq_pdf]
    exact integrable_pdf_mul_polynomial _
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_hermiteWave_mul_deriv n) (hL.sub hR) hB
  rw [integral_sub hL hR,sub_eq_zero] at h
  exact h

theorem integral_sq_deriv_hermiteWave_le (n : ℕ) :
    (∫ x, (deriv (hermiteWave n) x)^2) ≤
      ((n:ℝ)+1/2)*(∫ x, hermiteWave n x^2) := by
  rw [integral_sq_deriv_hermiteWave_eq,← integral_const_mul]
  refine integral_mono (integrable_frequency_mul_sq_hermiteWave n)
    ((integrable_sq_hermiteWave n).const_mul _) (fun x => ?_)
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (div_nonneg (sq_nonneg x) (by norm_num)))
    (sq_nonneg _)

theorem integral_Ioi_sq_deriv_hermiteWave (n : ℕ) (s : ℝ) :
    (∫ x in Ioi s, (deriv (hermiteWave n) x)^2) =
      -(hermiteWave n s*deriv (hermiteWave n) s)+
        ∫ x in Ioi s, hermiteWaveFrequencySq n x * hermiteWave n x^2 := by
  have hB₀ : Tendsto (fun x => hermiteWave n x*deriv (hermiteWave n) x) atTop (𝓝 0) :=
    (tendsto_pdf_mul_polynomial (wavePolynomial n*waveDerivativePolynomial n)).congr
      (fun x => (hermiteWave_mul_deriv_eq_pdf n x).symm)
  have hL := (integrable_sq_deriv_hermiteWave n).restrict (s := Ioi s)
  have hR := (integrable_frequency_mul_sq_hermiteWave n).restrict (s := Ioi s)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hasDerivAt_hermiteWave_mul_deriv n x)
    (hL.sub hR) hB₀
  rw [integral_sub hL hR,zero_sub] at h
  exact eq_add_of_sub_eq h

theorem integral_Ioi_sq_deriv_hermiteWave_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in Ioi s, (deriv (hermiteWave n) x)^2) ≤
      |hermiteWave n s*deriv (hermiteWave n) s|+
        hermiteWaveFrequencySq n s*(∫ x in Ioi s, hermiteWave n x^2) := by
  rw [integral_Ioi_sq_deriv_hermiteWave,← integral_const_mul]
  refine add_le_add (neg_le_abs _) ?_
  refine setIntegral_mono_on (integrable_frequency_mul_sq_hermiteWave n).restrict
    ((integrable_sq_hermiteWave n).const_mul _).restrict measurableSet_Ioi (fun x hx => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h := pow_le_pow_left₀ hs (mem_Ioi.mp hx).le 2
  unfold hermiteWaveFrequencySq
  linarith only [h]

end
end AggarwalHuang
