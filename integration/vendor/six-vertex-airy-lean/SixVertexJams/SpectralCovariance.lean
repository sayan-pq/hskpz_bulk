import SixVertexJams.MomentMeasure
import SixVertexJams.RowWalk
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Covariance in the spectral coordinates

The real exponential tilts of the moment measure give the probabilities
in (3.15). This file proves the differentiation rule (3.16) and the
free-walk part of Lemma 3.11.
-/

namespace SixVertexJams.Spectral

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

noncomputable section

/-- The probability (Q_\xi) in (3.15). -/
def spectralProbability (P : Parameters) (u : ℝ) : Measure ℝ :=
  (momentMeasure P).tilted (fun x => u * x)

private theorem momentMeasure_ne_zero (P : Parameters) : momentMeasure P ≠ 0 := by
  have hZero : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨neg_lt_zero.mpr P.gammaPlus_pos, P.gammaMinus_pos⟩
  intro h
  have hMoment := mgf_momentMeasure P hZero
  rw [h, mgf, integral_zero_measure] at hMoment
  exact (P.kernel_pos hZero).ne' hMoment.symm

theorem isProbabilityMeasure_spectralProbability (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    IsProbabilityMeasure (spectralProbability P u) := by
  letI : NeZero (momentMeasure P) := ⟨momentMeasure_ne_zero P⟩
  exact isProbabilityMeasure_tilted (integrable_exp_momentMeasure P hu)

/-- The expectation of a test function under the spectrally tilted measure. -/
def spectralExpectation (P : Parameters) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x, f x ∂spectralProbability P u

/-- The variable (X) in (3.15). -/
def spectralExponential (P : Parameters) (x : ℝ) : ℝ :=
  Real.exp (-P.gammaPlus * x)

theorem integral_spectralProbability (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (f : ℝ → ℝ) :
    spectralExpectation P f u =
      (∫ x, f x * Real.exp (u * x) ∂momentMeasure P) / P.kernel u := by
  rw [spectralExpectation, spectralProbability, integral_tilted]
  have hZ : (∫ x, Real.exp (u * x) ∂momentMeasure P) = P.kernel u := mgf_momentMeasure P hu
  rw [hZ, div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  exact .of_forall fun x => by simp only [smul_eq_mul]; ring

private theorem mem_momentStrip_of_pos {P : Parameters} {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) :
    u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hu.1, hu.2⟩

private theorem shifted_mem_momentStrip {P : Parameters} {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) :
    u - P.gammaPlus ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨by linarith [hu.1], by linarith [hu.2, P.gammaPlus_pos]⟩

private theorem integrable_absPow_mul_exp (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (n : ℕ) :
    Integrable (fun x => |x| ^ n * Real.exp (u * x)) (momentMeasure P) :=
  integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet
    (mem_interior_integrableExpSet_momentMeasure P hu) n

/-- Test functions of the growth allowed in (3.16) and their products
with the identity retain all required tilted moments. -/
theorem integrable_testFunction_moment (P : Parameters) {u C : ℝ} {n : ℕ}
    (hu : u ∈ Ioo 0 P.gammaMinus) {f : ℝ → ℝ} (hf : Measurable f)
    (hBound : ∀ x, |f x| ≤ C * (1 + spectralExponential P x) * (1 + |x| ^ n)) (j : ℕ) :
    Integrable (fun x => x ^ j * f x * Real.exp (u * x)) (momentMeasure P) := by
  let μ := momentMeasure P
  let g (v : ℝ) (x : ℝ) := |x| ^ j * Real.exp (v * x) + |x| ^ (j + n) * Real.exp (v * x)
  have hg (v : ℝ) (hv : v ∈ Ioo (-P.gammaPlus) P.gammaMinus) : Integrable (g v) μ :=
    (integrable_absPow_mul_exp P hv _).add (integrable_absPow_mul_exp P hv _)
  have hInt := ((hg u (mem_momentStrip_of_pos hu)).add
    (hg (u - P.gammaPlus) (shifted_mem_momentStrip hu))).const_mul C
  refine hInt.mono' (by fun_prop) (.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hExp : Real.exp ((u - P.gammaPlus) * x) =
      spectralExponential P x * Real.exp (u * x) := by
    rw [spectralExponential, ← Real.exp_add]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hBound x) (pow_nonneg (abs_nonneg x) j)) (Real.exp_pos (u * x)).le
  refine h.trans_eq ?_
  simp only [Pi.add_apply, g, hExp, pow_add]
  ring

private theorem hasDerivAt_integral_testFunction (P : Parameters) {u : ℝ} {f : ℝ → ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) (hf : Measurable f)
    (hInt : ∀ v ∈ Ioo 0 P.gammaMinus,
      Integrable (fun x => f x * Real.exp (v * x)) (momentMeasure P))
    (hIntMul : ∀ v ∈ Ioo 0 P.gammaMinus,
      Integrable (fun x => x * f x * Real.exp (v * x)) (momentMeasure P)) :
    HasDerivAt (fun v => ∫ x, f x * Real.exp (v * x) ∂momentMeasure P)
      (∫ x, x * f x * Real.exp (u * x) ∂momentMeasure P) u := by
  let ε := min u (P.gammaMinus - u) / 2
  have hε : 0 < ε := half_pos (lt_min hu.1 (sub_pos.mpr hu.2))
  have hεu : ε < u := by
    have h := min_le_left u (P.gammaMinus - u)
    dsimp [ε]
    linarith [hu.1]
  have hεg : ε < P.gammaMinus - u := by
    have h := min_le_right u (P.gammaMinus - u)
    dsimp [ε]
    linarith [hu.2]
  let D (v x : ℝ) := x * f x * Real.exp (v * x)
  have hIntMin : Integrable (D (u - ε)) (momentMeasure P) :=
    hIntMul _ ⟨sub_pos.mpr hεu, by linarith [hu.2]⟩
  have hIntMax : Integrable (D (u + ε)) (momentMeasure P) :=
    hIntMul _ ⟨by linarith [hu.1], by linarith⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v x => f x * Real.exp (v * x)) (F' := D)
    (bound := fun x => ‖D (u - ε) x‖ + ‖D (u + ε) x‖) (Metric.ball_mem_nhds u hε)
    (.of_forall fun v => by fun_prop) (hInt u hu) (by unfold D; fun_prop) ?_
    (hIntMin.norm.add hIntMax.norm) ?_).2
  · refine .of_forall fun x v hv => ?_
    have hDist : |v - u| < ε := by simpa [Real.dist_eq] using hv
    have hLow : u - ε ≤ v := by linarith [(abs_lt.mp hDist).1]
    have hHigh : v ≤ u + ε := by linarith [(abs_lt.mp hDist).2]
    simp only [D, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hx : 0 ≤ x
    · have h := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hHigh hx))
        (mul_nonneg (norm_nonneg x) (norm_nonneg (f x)))
      exact h.trans (le_add_of_nonneg_left (by positivity))
    · have h := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hLow (le_of_not_ge hx)))
        (mul_nonneg (norm_nonneg x) (norm_nonneg (f x)))
      exact h.trans (le_add_of_nonneg_right (by positivity))
  · refine .of_forall fun x v _ => ?_
    have h := (((hasDerivAt_id' v).mul_const x).exp).const_mul (f x)
    convert h using 1
    unfold D
    ring

private theorem hasDerivAt_kernel_expectation (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    HasDerivAt P.kernel (∫ x, x * Real.exp (u * x) ∂momentMeasure P) u := by
  have hMGF := hasDerivAt_mgf (mem_interior_integrableExpSet_momentMeasure P hu)
  exact hMGF.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hu).mono fun _ h => (mgf_momentMeasure P h).symm)

theorem covariance_eq_product_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    covariance f g μ = (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  unfold covariance
  set F := ∫ x, f x ∂μ
  set G := ∫ x, g x ∂μ
  simp only [sub_mul]
  simp only [mul_sub]
  let f₁ (x : ℝ) := f x * g x
  let f₂ (x : ℝ) := f x * G
  let f₃ (x : ℝ) := F * g x
  let f₄ (_ : ℝ) := F * G
  have h₁ : Integrable f₁ μ := hfg
  have h₂ : Integrable f₂ μ := hf.mul_const G
  have h₃ : Integrable f₃ μ := hg.const_mul F
  have h₄ : Integrable f₄ μ := integrable_const _
  change (∫ x, ((f₁ - f₂) - (f₃ - f₄)) x ∂μ) = _
  calc
    _ = (∫ x, (f₁ - f₂) x ∂μ) - (∫ x, (f₃ - f₄) x ∂μ) :=
      integral_sub (h₁.sub h₂) (h₃.sub h₄)
    _ = ((∫ x, f₁ x ∂μ) - (∫ x, f₂ x ∂μ)) -
        ((∫ x, f₃ x ∂μ) - (∫ x, f₄ x ∂μ)) :=
      congrArg₂ (· - ·) (integral_sub h₁ h₂) (integral_sub h₃ h₄)
    _ = _ := by
      simp only [f₁, f₂, f₃, f₄, integral_mul_const, integral_const_mul, integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring

/-- The differentiation rule (3.16) on the positive spectral strip. -/
theorem hasDerivAt_spectralExpectation (P : Parameters) {u C : ℝ} {n : ℕ}
    (hu : u ∈ Ioo 0 P.gammaMinus) {f : ℝ → ℝ} (hf : Measurable f)
    (hBound : ∀ x, |f x| ≤ C * (1 + spectralExponential P x) * (1 + |x| ^ n)) :
    HasDerivAt (spectralExpectation P f)
      (covariance id f (spectralProbability P u)) u := by
  have hU := mem_momentStrip_of_pos hu
  letI : IsProbabilityMeasure (spectralProbability P u) :=
    isProbabilityMeasure_spectralProbability P hU
  have hInt (v : ℝ) (hv : v ∈ Ioo 0 P.gammaMinus) :
      Integrable (fun x => f x * Real.exp (v * x)) (momentMeasure P) := by
    simpa only [pow_zero, one_mul] using integrable_testFunction_moment P hv hf hBound 0
  have hIntMul (v : ℝ) (hv : v ∈ Ioo 0 P.gammaMinus) :
      Integrable (fun x => x * f x * Real.exp (v * x)) (momentMeasure P) := by
    simpa only [pow_one] using integrable_testFunction_moment P hv hf hBound 1
  have hTiltI (g : ℝ → ℝ) (h : Integrable (fun x => g x * Real.exp (u * x)) (momentMeasure P)) :
      Integrable g (spectralProbability P u) := by
    apply (integrable_tilted_iff (integrable_exp_momentMeasure P hU) g).mpr
    simpa only [smul_eq_mul, mul_comm (Real.exp _)] using h
  rw [covariance_eq_product_integral
    (hTiltI id (by simpa only [id_eq, pow_one] using
      integrable_pow_mul_exp_momentMeasure P hU 1))
    (hTiltI f (hInt u hu)) (hTiltI (fun x => x * f x) (hIntMul u hu))]
  change HasDerivAt (spectralExpectation P f)
    (spectralExpectation P (fun x => x * f x) u -
      spectralExpectation P id u * spectralExpectation P f u) u
  rw [integral_spectralProbability P hU, integral_spectralProbability P hU,
    integral_spectralProbability P hU]
  have h := (hasDerivAt_integral_testFunction P hu hf hInt hIntMul).div
    (hasDerivAt_kernel_expectation P hU) (P.kernel_pos hU).ne'
  convert h.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hU).mono fun _ hv => integral_spectralProbability P hv f) using 1
  simp only [id_eq]
  field_simp [(P.kernel_pos hU).ne']
  rw [show (∫ x, x * f x * Real.exp (x * u) ∂momentMeasure P) =
    (∫ x, x * f x * Real.exp (u * x) ∂momentMeasure P) from
      integral_congr_ae (.of_forall fun x => by simp only [mul_comm x u])]
  ring

/-- The spectral expectation of (X) equals the walk mean in Lemma 3.11. -/
theorem spectralExpectation_exponential_eq_stepMean (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) :
    spectralExpectation P (spectralExponential P) u = stepMean P.weights (P.tilt u) := by
  rw [integral_spectralProbability P (mem_momentStrip_of_pos hu), P.stepMean_tilt hu,
    P.kernel_complement]
  congr 1
  have hM := mgf_momentMeasure P (shifted_mem_momentStrip hu)
  rw [mgf] at hM
  rw [← hM]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change spectralExponential P x * Real.exp (u * x) =
    Real.exp ((u - P.gammaPlus) * x)
  rw [spectralExponential, ← Real.exp_add]
  congr 1
  ring

/-- The variance in Lemma 3.11 is the negative covariance divided by
the kernel, and is strictly positive on the positive spectral strip. -/
theorem rowVariance_eq_covariance (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) :
    rowVariance ((P.weights.c / P.weights.b) ^ 2) (P.tilt u) =
      -covariance id (spectralExponential P) (spectralProbability P u) / P.kernel u ∧
    0 < rowVariance ((P.weights.c / P.weights.b) ^ 2) (P.tilt u) := by
  have hU := mem_momentStrip_of_pos hu
  have hMeas : Measurable (spectralExponential P) := by unfold spectralExponential; fun_prop
  have hBound (x : ℝ) : |spectralExponential P x| ≤
      1 * (1 + spectralExponential P x) * (1 + |x| ^ (0 : ℕ)) := by
    have hp : 0 < spectralExponential P x := Real.exp_pos _
    simp only [abs_of_pos hp, pow_zero, one_mul]
    linarith
  have hCov := hasDerivAt_spectralExpectation P hu hMeas hBound
  have hMean := (hasDerivAt_stepMean P.weights (P.tilt_pos hu)).comp u (P.hasDerivAt_tilt hU)
  have hEq := hCov.unique (hMean.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hu).mono fun _ h => spectralExpectation_exponential_eq_stepMean P h))
  refine ⟨(eq_div_iff (P.kernel_pos hU).ne').mpr ?_, ?_⟩
  · linarith
  · exact rowVariance_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2) (P.tilt_pos hu)

end

end SixVertexJams.Spectral
