import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import AHPortCompat
import SixVertexJams.ProbeHeatKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier inversion for the uncapped probe walk
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal Interval

noncomputable section

/-- The exponential wave used in the lattice Fourier inversion. -/
def probeWave (t x : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))

theorem norm_probeWave (t x : ℝ) : ‖probeWave t x‖ = 1 := by
  simp [probeWave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem probeWave_add (t x y : ℝ) : probeWave t (x + y) = probeWave t x * probeWave t y := by
  simp only [probeWave, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem probeWave_sub (t x y : ℝ) : probeWave t (x - y) = probeWave t x * probeWave t (-y) := by
  rw [sub_eq_add_neg, probeWave_add]

theorem probeWave_sum {ι : Type*} (s : Finset ι) (t : ℝ) (x : ι → ℝ) :
    probeWave t (∑ i ∈ s, x i) = ∏ i ∈ s, probeWave t (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probeWave]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, probeWave_add, ih]

/-- The characteristic function of one probe increment. -/
def stepCharacteristic (W : Weights) (lam t : ℝ) : ℂ :=
  ∑' d : ℕ, (stepMass W lam d : ℂ) * probeWave t d

theorem summable_norm_stepCharacteristic (W : Weights) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    Summable fun d : ℕ => ‖(stepMass W lam d : ℂ) * probeWave t d‖ := by
  simpa only [norm_mul, norm_probeWave, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (stepMass_pos W hlam _).le] using (hasSum_stepMass W hlam).summable

private theorem integrable_probeWave (μ : Measure ℕ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun d : ℕ => probeWave t d) μ := by
  exact Integrable.of_bound (measurable_of_countable (fun d : ℕ => probeWave t d)).aestronglyMeasurable
    1 (Eventually.of_forall fun d => (norm_probeWave t d).le)

theorem stepCharacteristic_eq_integral (W : Weights) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    stepCharacteristic W lam t = ∫ d : ℕ, probeWave t d ∂(stepPMF W hlam).toMeasure := by
  rw [integral_countable (integrable_probeWave _ t)]
  apply tsum_congr
  intro d
  simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply,
    ENNReal.toReal_ofReal (stepMass_pos W hlam _).le, Complex.real_smul]

private def endpointMeasure (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : Measure ℕ :=
  (probeProductMeasure W hlam n).map (fun x : Fin n → ℕ => ∑ i, x i)

private instance endpointMeasure_isProbability (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    IsProbabilityMeasure (endpointMeasure W hlam n) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

private theorem endpointMeasure_singleton (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n d : ℕ) :
    (endpointMeasure W hlam n).real {d} = endpointMass W lam n d := by
  rw [Measure.real, endpointMeasure, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  exact probeProductMeasure_sum_eq_endpointMass W hlam n d

theorem endpointMass_nonneg (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n d : ℕ) :
    0 ≤ endpointMass W lam n d := by
  rw [← endpointMeasure_singleton W hlam]
  exact ENNReal.toReal_nonneg

theorem hasSum_endpointMass (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    HasSum (endpointMass W lam n) 1 := by
  let μ := endpointMeasure W hlam n
  have hU : (⋃ d : ℕ, {d}) = (univ : Set ℕ) := by ext; simp
  have he : (∑' d : ℕ, μ {d}) = 1 := by
    rw [← measure_iUnion (fun i j hij => disjoint_singleton.mpr hij) (fun _ => measurableSet_singleton _),
      hU, measure_univ]
  have h := ENNReal.hasSum_toReal (show (∑' d : ℕ, μ {d}) ≠ ∞ by rw [he]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun d => measure_ne_top μ {d}), he, ENNReal.toReal_one] at h
  exact h.congr_fun fun d => (endpointMeasure_singleton W hlam n d).symm

/-- The Fourier transform of the distribution of a sum is the power of the one-step transform. -/
theorem endpointMass_characteristic (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (t : ℝ) :
    (∑' d : ℕ, (endpointMass W lam n d : ℂ) * probeWave t d) = (stepCharacteristic W lam t) ^ n := by
  let μ := endpointMeasure W hlam n
  have hI := integral_countable (integrable_probeWave μ t)
  simp only [endpointMeasure_singleton W hlam, Complex.real_smul, μ] at hI
  rw [← hI, stepCharacteristic_eq_integral W hlam, endpointMeasure]
  rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hProd (x : Fin n → ℕ) : probeWave t ((∑ i, x i : ℕ) : ℝ) = ∏ i, probeWave t (x i) := by
    rw [Nat.cast_sum, probeWave_sum]
  simp only [hProd, probeProductMeasure]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (μ := (stepPMF W hlam).toMeasure) (fun d : ℕ => probeWave t d))

private theorem integral_probeWave_int (j : ℤ) :
    (∫ t in -Real.pi..Real.pi, probeWave t (j : ℝ)) = if j = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [probeWave, intervalIntegral.integral_const, two_mul, sub_neg_eq_add, Complex.real_smul]
  rw [if_neg hj]
  let c : ℂ := Complex.I * (j : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hj)
  have hD (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c) / c) (probeWave t (j : ℝ)) t := by
    have h := ((((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).mul_const c).cexp).div_const c
    have hEq : Complex.exp ((t : ℂ) * c) * (1 * c) / c = probeWave t (j : ℝ) := by
      rw [one_mul, mul_div_cancel_right₀ _ hc]
      simp only [probeWave, Complex.ofReal_intCast, c, mul_assoc]
    convert h using 1
    · rfl
    · exact hEq.symm
  have hC : Continuous (fun t => probeWave t (j : ℝ)) := by unfold probeWave; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hC.intervalIntegrable _ _)]
  have hExp : Complex.exp ((Real.pi : ℂ) * c) = Complex.exp (((-Real.pi : ℝ) : ℂ) * c) := by
    have h := Complex.exp_int_mul_two_pi_mul_I j
    rw [← mul_one (Complex.exp (((-Real.pi : ℝ) : ℂ) * c)), ← h, ← Complex.exp_add]
    congr 1
    push_cast
    unfold c
    ring
  rw [hExp, sub_self]

/-- Lattice Fourier inversion for the actual transition probability. -/
theorem endpointMass_fourier (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n d : ℕ) :
    (∫ t in -Real.pi..Real.pi, (stepCharacteristic W lam t) ^ n * probeWave t (-(d : ℝ))) =
      (2 * Real.pi : ℂ) * (endpointMass W lam n d : ℂ) := by
  let A := Set.Ioc (-Real.pi) Real.pi
  let f (j : ℕ) (t : ℝ) : ℂ := (endpointMass W lam n j : ℂ) * probeWave t ((j : ℝ) - (d : ℝ))
  have hC (j : ℕ) : Continuous (f j) := by unfold f probeWave; fun_prop
  have hNorm (j : ℕ) (t : ℝ) : ‖f j t‖ = endpointMass W lam n j := by
    simp only [f, norm_mul, norm_probeWave, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (endpointMass_nonneg W hlam n j)]
  have hfi (j : ℕ) : Integrable (f j) (volume.restrict A) := by
    exact ((hC j).intervalIntegrable (-Real.pi) Real.pi).1
  have hSum : Summable (fun j : ℕ => ∫ t, ‖f j t‖ ∂(volume.restrict A)) := by
    have h := (hasSum_endpointMass W hlam n).summable.mul_left ((volume.restrict A).real univ)
    simpa only [hNorm, integral_const, smul_eq_mul] using h
  have hEq := integral_tsum_of_summable_integral_norm hfi hSum
  have hVol : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
  have hJ (j : ℕ) : (∫ t, f j t ∂(volume.restrict A)) =
      if j = d then (2 * Real.pi : ℂ) * (endpointMass W lam n d : ℂ) else 0 := by
    rw [← intervalIntegral.integral_of_le hVol, intervalIntegral.integral_const_mul]
    change (endpointMass W lam n j : ℂ) * (∫ t in -Real.pi..Real.pi, probeWave t ((j : ℝ) - (d : ℝ))) = _
    have hCast : ((j : ℝ) - (d : ℝ)) = (((j : ℤ) - (d : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hCast, integral_probeWave_int]
    by_cases h : j = d
    · subst j
      simp [mul_comm]
    · have h' : (j : ℤ) - (d : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      simp [h, h']
  simp only [hJ, tsum_ite_eq] at hEq
  rw [intervalIntegral.integral_of_le hVol, hEq]
  apply integral_congr_ae
  filter_upwards with t
  rw [← endpointMass_characteristic W hlam, ← tsum_mul_right]
  congr 1
  funext j
  simp only [f, probeWave_sub, mul_assoc]

end

end SixVertexJams.Probe
