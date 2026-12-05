module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Characteristic function estimates for finite rows of a triangular array -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

/-- On the imaginary axis, the characteristic-function Taylor approximation has a
uniform cubic remainder with no exponential moment assumption. -/
theorem norm_exp_imaginary_sub_quadratic_le (t : ℝ) :
    let z := (t : ℂ) * Complex.I
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ (Real.exp 1 + 4) * |t| ^ 3 := by
  let z := (t : ℂ) * Complex.I
  have hz : ‖z‖ = |t| := by simp [z]
  have hone : ‖(1 : ℂ)‖ = 1 := by simp
  have hexp : ‖Complex.exp z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  change ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ _
  by_cases h : |t| ≤ 1
  · have hTaylor := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
    norm_num [Finset.sum_range_succ, hz] at hTaylor
    calc
      _ ≤ |t| ^ 3 * Real.exp |t| := hTaylor
      _ ≤ |t| ^ 3 * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (by positivity)
      _ ≤ _ := by nlinarith [pow_nonneg (abs_nonneg t) 3]
  · have ht : 1 < |t| := lt_of_not_ge h
    have hsq : |t| ≤ |t| ^ 2 := by nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.2 ht.le)]
    have hcube : |t| ^ 2 ≤ |t| ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg |t|) (sub_nonneg.2 ht.le)]
    calc
      _ ≤ ‖Complex.exp z‖ + ‖1 + z + z ^ 2 / 2‖ := norm_sub_le _ _
      _ ≤ 1 + ((1 + |t|) + |t| ^ 2 / 2) := by
        rw [hexp]
        apply add_le_add_right
        calc
          _ ≤ ‖(1 : ℂ) + z‖ + ‖z ^ 2 / 2‖ := norm_add_le _ _
          _ ≤ _ := by
            rw [Complex.norm_div, Complex.norm_pow, hz, Complex.norm_ofNat]
            exact add_le_add_left (by simpa only [hz, hone] using norm_add_le (1 : ℂ) z) _
      _ ≤ 4 * |t| ^ 3 := by linarith
      _ ≤ _ := by nlinarith [Real.exp_pos 1, pow_nonneg (abs_nonneg t) 3]

/-- Products of characteristic functions can be compared term by term because both
families of factors lie in the complex unit disk. -/
theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    let F := ∏ j ∈ s, f j
    let G := ∏ j ∈ s, g j
    have hsF : ‖F‖ ≤ 1 := by
      rw [show ‖F‖ = ∏ j ∈ s, ‖f j‖ from Complex.norm_prod _ _]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hgi := hg i (Finset.mem_insert_self i s)
    have htel : f i * F - g i * G = (f i - g i) * F + g i * (F - G) := by ring
    change ‖f i * F - g i * G‖ ≤ _
    rw [htel]
    calc
      _ ≤ ‖f i - g i‖ * ‖F‖ + ‖g i‖ * ‖F - G‖ := by
        simpa only [Complex.norm_mul] using norm_add_le ((f i - g i) * F) (g i * (F - G))
      _ ≤ ‖f i - g i‖ + ‖F - G‖ :=
        add_le_add (mul_le_of_le_one_right (norm_nonneg _) hsF)
          (mul_le_of_le_one_left (norm_nonneg _) hgi)
      _ ≤ _ := add_le_add_right (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))) _

/-- The quadratic characteristic-function approximation for a centered variable.
The cubic remainder is controlled by its absolute third moment. -/
theorem norm_charFun_map_one_sub_quadratic_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (h1 : Integrable X μ) (h2 : Integrable (fun ω ↦ X ω ^ 2) μ)
    (h3 : Integrable (fun ω ↦ |X ω| ^ 3) μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    ‖charFun (μ.map X) 1 - (1 - (↑(∫ ω, X ω ^ 2 ∂μ) : ℂ) / 2)‖ ≤
      (Real.exp 1 + 4) * ∫ ω, |X ω| ^ 3 ∂μ := by
  let E (ω : Ω) := Complex.exp ((X ω : ℂ) * Complex.I)
  let L (ω : Ω) := (X ω : ℂ) * Complex.I
  let Q (ω : Ω) := (↑(X ω ^ 2) : ℂ) * (1 / 2)
  let P (ω : Ω) := 1 + L ω - Q ω
  have hE : Integrable E μ := by
    refine (integrable_const (1 : ℝ)).mono' (by dsimp [E]; fun_prop) ?_
    exact Filter.Eventually.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I (X ω)).le
  have hL : Integrable L μ := h1.ofReal.mul_const _
  have hQ : Integrable Q μ := h2.ofReal.mul_const _
  have hP : Integrable P μ := ((integrable_const (1 : ℂ)).add hL).sub hQ
  have hphi : charFun (μ.map X) 1 = ∫ ω, E ω ∂μ := by
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
    simp [E]
  have hpoly : (∫ ω, P ω ∂μ) = 1 - (↑(∫ ω, X ω ^ 2 ∂μ) : ℂ) / 2 := by
    have hsum : Integrable (fun ω ↦ (1 : ℂ) + L ω) μ := (integrable_const _).add hL
    rw [show P = (fun ω ↦ (1 : ℂ) + L ω - Q ω) from rfl, integral_sub hsum hQ,
      integral_add (integrable_const _) hL]
    simp only [L, Q, integral_mul_const, integral_complex_ofReal, hmean,
      Complex.ofReal_zero, zero_mul, add_zero, integral_const, probReal_univ, one_smul]
    ring
  rw [hphi, ← hpoly, ← integral_sub hE hP, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h3.const_mul _) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hpoly_eq : 1 + (X ω : ℂ) * Complex.I + ((X ω : ℂ) * Complex.I) ^ 2 / 2 = P ω := by
    simp only [P, L, Q, Complex.ofReal_pow, mul_pow, Complex.I_sq]
    ring
  rw [← hpoly_eq]
  exact norm_exp_imaginary_sub_quadratic_le (X ω)

private theorem norm_gaussianFactor_sub_linear_le {u : ℝ} (hu : 0 ≤ u) :
    ‖(Complex.exp (-(u : ℂ))) - (1 - (u : ℂ))‖ ≤ u ^ 2 := by
  by_cases h : u ≤ 1
  · have hsmall : ‖-(u : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg hu] using h
    have := Complex.norm_exp_sub_one_sub_id_le hsmall
    have heq : Complex.exp (-(u : ℂ)) - 1 - -(u : ℂ) =
        Complex.exp (-(u : ℂ)) - (1 - (u : ℂ)) := by ring
    simpa only [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu] using this
  · have hlarge : 1 ≤ u := le_of_lt (lt_of_not_ge h)
    have hexp := (Real.exp_le_one_iff.2 (neg_nonpos.mpr hu))
    have hnonneg : 0 ≤ Real.exp (-u) - (1 - u) := by linarith [Real.exp_pos (-u)]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    nlinarith [mul_nonneg hu (sub_nonneg.2 hlarge)]

/-- One row of independent centered variables can be compared to its matching Gaussian
using the sum of the third moments and the sum of the squared variance contributions. -/
theorem norm_charFun_indep_sum_one_sub_exp_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι) (X : ι → Ω → ℝ)
    (hind : iIndepFun X μ) (hX : ∀ i ∈ s, Measurable (X i))
    (h1 : ∀ i ∈ s, Integrable (X i) μ) (h2 : ∀ i ∈ s, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (h3 : ∀ i ∈ s, Integrable (fun ω ↦ |X i ω| ^ 3) μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) :
    let v i := (∫ ω, X i ω ^ 2 ∂μ) / 2
    ‖charFun (μ.map (fun ω ↦ ∑ i ∈ s, X i ω)) 1 - Complex.exp (-(↑(∑ i ∈ s, v i) : ℂ))‖ ≤
      (Real.exp 1 + 4) * (∑ i ∈ s, ∫ ω, |X i ω| ^ 3 ∂μ) + ∑ i ∈ s, (v i) ^ 2 := by
  let v i := (∫ ω, X i ω ^ 2 ∂μ) / 2
  have hv (i : ι) : 0 ≤ v i := div_nonneg (integral_nonneg fun ω ↦ sq_nonneg (X i ω)) (by norm_num)
  let f (i : ι) := charFun (μ.map (X i)) 1
  let g (i : ι) := Complex.exp (-(v i : ℂ))
  have hf (i : ι) (hi : i ∈ s) : ‖f i‖ ≤ 1 := by
    let : IsProbabilityMeasure (μ.map (X i)) :=
      (Measure.isProbabilityMeasure_map_iff (hX i hi).aemeasurable).2 inferInstance
    exact norm_charFun_le_one _
  have hg (i : ι) (_ : i ∈ s) : ‖g i‖ ≤ 1 := by
    simp only [g, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.2 (neg_nonpos.mpr (hv i))
  have hf_prod : charFun (μ.map (fun ω ↦ ∑ i ∈ s, X i ω)) 1 = ∏ i ∈ s, f i := by
    rw [(hind.restrict s).charFun_map_fun_finsetSum_eq_prod (fun i hi ↦ (hX i hi).aemeasurable),
      Finset.prod_apply]
  have hg_prod : Complex.exp (-(↑(∑ i ∈ s, v i) : ℂ)) = ∏ i ∈ s, g i := by
    rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib, Complex.exp_sum]
  change ‖charFun (μ.map (fun ω ↦ ∑ i ∈ s, X i ω)) 1 -
    Complex.exp (-(↑(∑ i ∈ s, v i) : ℂ))‖ ≤ _
  rw [hf_prod, hg_prod, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_prod_sub_prod_le_sum s f g hf hg).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have ht := norm_charFun_map_one_sub_quadratic_le (hX i hi) (h1 i hi) (h2 i hi) (h3 i hi) (hmean i hi)
  have hq : (↑(∫ ω, X i ω ^ 2 ∂μ) : ℂ) / 2 = (v i : ℂ) := by simp [v, Complex.ofReal_div]
  rw [hq] at ht
  calc
    _ ≤ ‖f i - (1 - (v i : ℂ))‖ + ‖(1 - (v i : ℂ)) - g i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [norm_sub_rev (1 - (v i : ℂ))]
      exact add_le_add ht (norm_gaussianFactor_sub_linear_le (hv i))

/-- A normalized triangular array has the expected Gaussian characteristic limit at
one. Apply this to any scaled real projection to recover the characteristic limit
at the corresponding test vector. -/
theorem tendsto_charFun_indep_sum_one_of_moments {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] (s : ℕ → Finset ι) (X : ℕ → ι → Ω → ℝ)
    (hind : ∀ N, iIndepFun (X N) (μ N))
    (hX : ∀ N i, i ∈ s N → Measurable (X N i))
    (h1 : ∀ N i, i ∈ s N → Integrable (X N i) (μ N))
    (h2 : ∀ N i, i ∈ s N → Integrable (fun ω ↦ X N i ω ^ 2) (μ N))
    (h3 : ∀ N i, i ∈ s N → Integrable (fun ω ↦ |X N i ω| ^ 3) (μ N))
    (hmean : ∀ N i, i ∈ s N → ∫ ω, X N i ω ∂(μ N) = 0)
    {a : ℝ}
    (hvar : Tendsto (fun N ↦ ∑ i ∈ s N, (∫ ω, X N i ω ^ 2 ∂(μ N)) / 2) atTop (𝓝 a))
    (hsmall3 : Tendsto (fun N ↦ ∑ i ∈ s N, ∫ ω, |X N i ω| ^ 3 ∂(μ N)) atTop (𝓝 0))
    (hsmall4 : Tendsto (fun N ↦ ∑ i ∈ s N, ((∫ ω, X N i ω ^ 2 ∂(μ N)) / 2) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N ↦ charFun ((μ N).map (fun ω ↦ ∑ i ∈ s N, X N i ω)) 1) atTop
      (𝓝 (Complex.exp (-(a : ℂ)))) := by
  let f (N : ℕ) := charFun ((μ N).map (fun ω ↦ ∑ i ∈ s N, X N i ω)) 1
  let g (N : ℕ) := Complex.exp (-(↑(∑ i ∈ s N, (∫ ω, X N i ω ^ 2 ∂(μ N)) / 2) : ℂ))
  have hg : Tendsto g atTop (𝓝 (Complex.exp (-(a : ℂ)))) := by
    exact (Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hvar).neg))
  have herr : Tendsto (fun N ↦ (Real.exp 1 + 4) * (∑ i ∈ s N, ∫ ω, |X N i ω| ^ 3 ∂(μ N)) +
      ∑ i ∈ s N, ((∫ ω, X N i ω ^ 2 ∂(μ N)) / 2) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hsmall3.const_mul (Real.exp 1 + 4)).add hsmall4
  have hnorm : Tendsto (fun N ↦ ‖f N - g N‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦
      norm_charFun_indep_sum_one_sub_exp_le (s N) (X N) (hind N) (hX N) (h1 N) (h2 N) (h3 N) (hmean N)) herr
  have hdiff : Tendsto (fun N ↦ f N - g N) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  simpa only [sub_add_cancel, zero_add] using hdiff.add hg

/-- The Gaussian characteristic limit holds at every real argument, with the variance
given by the limit of the sums of the row variances. -/
theorem tendsto_charFun_indep_sum_of_moments {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] (s : ℕ → Finset ι) (X : ℕ → ι → Ω → ℝ)
    (hind : ∀ N, iIndepFun (X N) (μ N))
    (hX : ∀ N i, i ∈ s N → Measurable (X N i))
    (h1 : ∀ N i, i ∈ s N → Integrable (X N i) (μ N))
    (h2 : ∀ N i, i ∈ s N → Integrable (fun ω ↦ X N i ω ^ 2) (μ N))
    (h3 : ∀ N i, i ∈ s N → Integrable (fun ω ↦ |X N i ω| ^ 3) (μ N))
    (hmean : ∀ N i, i ∈ s N → ∫ ω, X N i ω ∂(μ N) = 0)
    {a : ℝ}
    (hvar : Tendsto (fun N ↦ ∑ i ∈ s N, (∫ ω, X N i ω ^ 2 ∂(μ N)) / 2) atTop (𝓝 a))
    (hsmall3 : Tendsto (fun N ↦ ∑ i ∈ s N, ∫ ω, |X N i ω| ^ 3 ∂(μ N)) atTop (𝓝 0))
    (hsmall4 : Tendsto (fun N ↦ ∑ i ∈ s N, ((∫ ω, X N i ω ^ 2 ∂(μ N)) / 2) ^ 2) atTop (𝓝 0))
    (t : ℝ) : Tendsto (fun N ↦ charFun ((μ N).map (fun ω ↦ ∑ i ∈ s N, X N i ω)) t) atTop
      (𝓝 (Complex.exp (-(↑(t ^ 2 * a) : ℂ)))) := by
  let Y (N : ℕ) (i : ι) (ω : Ω) := t * X N i ω
  have hY (N : ℕ) (i : ι) (hi : i ∈ s N) : Measurable (Y N i) := (hX N i hi).const_mul _
  have hY2 (N : ℕ) (i : ι) (hi : i ∈ s N) : Integrable (fun ω ↦ Y N i ω ^ 2) (μ N) := by
    simpa only [Y, mul_pow] using (h2 N i hi).const_mul (t ^ 2)
  have hY3 (N : ℕ) (i : ι) (hi : i ∈ s N) : Integrable (fun ω ↦ |Y N i ω| ^ 3) (μ N) := by
    simpa only [Y, abs_mul, mul_pow] using (h3 N i hi).const_mul (|t| ^ 3)
  have hchar (N : ℕ) : charFun ((μ N).map (fun ω ↦ ∑ i ∈ s N, Y N i ω)) 1 =
      charFun ((μ N).map (fun ω ↦ ∑ i ∈ s N, X N i ω)) t := by
    simp only [Y, ← Finset.mul_sum]
    rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun i hi ↦ (hX N i hi).aemeasurable), mul_one]
  simp_rw [← hchar]
  apply tendsto_charFun_indep_sum_one_of_moments s Y
    (fun N ↦ (hind N).comp (fun _ x ↦ t * x) (fun _ ↦ measurable_const.mul measurable_id))
    hY (fun N i hi ↦ (h1 N i hi).const_mul t) hY2 hY3
  · intro N i hi
    simp only [Y, integral_const_mul, hmean N i hi, mul_zero]
  · simpa only [Y, mul_pow, integral_const_mul, mul_div_assoc, ← Finset.mul_sum] using
      hvar.const_mul (t ^ 2)
  · simpa only [Y, abs_mul, mul_pow, integral_const_mul, ← Finset.mul_sum, mul_zero] using
      hsmall3.const_mul (|t| ^ 3)
  · simpa only [Y, mul_pow, integral_const_mul, mul_div_assoc, ← Finset.mul_sum, mul_zero] using
      hsmall4.const_mul ((t ^ 2) ^ 2)

/-- Scalar triangular-array central limit theorem under small aggregate third moments
and squared variance contributions. It applies to changing independent laws in each row. -/
theorem tendstoInDistribution_indep_sum_gaussian_of_moments {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] (s : ℕ → Finset ι) (X : ℕ → ι → Ω → ℝ)
    (hind : ∀ N, iIndepFun (X N) (μ N))
    (hX : ∀ N i, i ∈ s N → Measurable (X N i))
    (h1 : ∀ N i, i ∈ s N → Integrable (X N i) (μ N))
    (h2 : ∀ N i, i ∈ s N → Integrable (fun ω ↦ X N i ω ^ 2) (μ N))
    (h3 : ∀ N i, i ∈ s N → Integrable (fun ω ↦ |X N i ω| ^ 3) (μ N))
    (hmean : ∀ N i, i ∈ s N → ∫ ω, X N i ω ∂(μ N) = 0)
    {σ : ℝ≥0}
    (hvar : Tendsto (fun N ↦ ∑ i ∈ s N, (∫ ω, X N i ω ^ 2 ∂(μ N)) / 2) atTop (𝓝 ((σ : ℝ) / 2)))
    (hsmall3 : Tendsto (fun N ↦ ∑ i ∈ s N, ∫ ω, |X N i ω| ^ 3 ∂(μ N)) atTop (𝓝 0))
    (hsmall4 : Tendsto (fun N ↦ ∑ i ∈ s N, ((∫ ω, X N i ω ^ 2 ∂(μ N)) / 2) ^ 2) atTop (𝓝 0)) :
    TendstoInDistribution (fun N ω ↦ ∑ i ∈ s N, X N i ω) atTop (id : ℝ → ℝ)
      μ (gaussianReal 0 σ) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun N ↦ Finset.aemeasurable_fun_sum _ fun i hi ↦ (hX N i hi).aemeasurable)
    measurable_id.aemeasurable fun t ↦ ?_
  rw [Measure.map_id, charFun_gaussianReal]
  have h := tendsto_charFun_indep_sum_of_moments s X hind hX h1 h2 h3 hmean hvar hsmall3 hsmall4 t
  convert h using 3
  push_cast
  ring

private theorem abs_pow_le_one_add_fourth (x : ℝ) {p : ℕ} (hp : p ≤ 4) :
    |x| ^ p ≤ 1 + x ^ 4 := by
  have hfour : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [← hfour]
  by_cases hx : |x| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg x) hx).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hx)) hp).trans (le_add_of_nonneg_left zero_le_one)

/-- A uniform fourth moment makes the small-summand criteria automatic for a
standardized array with vanishing largest coefficient and converging square sums. -/
theorem tendstoInDistribution_weighted_indep_sum_gaussian {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] (s : ℕ → Finset ι) (X : ℕ → ι → Ω → ℝ)
    (coef : ℕ → ι → ℝ) (hind : ∀ N, iIndepFun (X N) (μ N))
    (hX : ∀ N i, i ∈ s N → Measurable (X N i))
    (hint : ∀ N i, i ∈ s N → Integrable (fun ω ↦ X N i ω ^ 4) (μ N))
    (hmean : ∀ N i, i ∈ s N → ∫ ω, X N i ω ∂(μ N) = 0)
    (hstd : ∀ N i, i ∈ s N → ∫ ω, X N i ω ^ 2 ∂(μ N) = 1)
    {σ : ℝ≥0} {C M : ℝ} (hM : 0 ≤ M) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hvar : Tendsto (fun N ↦ ∑ i ∈ s N, coef N i ^ 2) atTop (𝓝 (σ : ℝ)))
    (hrows : ∀ᶠ N in atTop, (∀ i ∈ s N, |coef N i| ≤ δ N) ∧
      (∑ i ∈ s N, coef N i ^ 2) ≤ C ∧ ∀ i ∈ s N, ∫ ω, X N i ω ^ 4 ∂(μ N) ≤ M) :
    TendstoInDistribution (fun N ω ↦ ∑ i ∈ s N, coef N i * X N i ω) atTop (id : ℝ → ℝ)
      μ (gaussianReal 0 σ) := by
  let Y (N : ℕ) (i : ι) (ω : Ω) := coef N i * X N i ω
  have hbound (N : ℕ) (i : ι) (hi : i ∈ s N) :
      Integrable (fun ω ↦ 1 + X N i ω ^ 4) (μ N) := (integrable_const _).add (hint N i hi)
  have habs (N : ℕ) (i : ι) (hi : i ∈ s N) (p : ℕ) (hp : p ≤ 4) :
      Integrable (fun ω ↦ |X N i ω| ^ p) (μ N) := by
    have hm := hX N i hi
    have hm' : Measurable (fun ω ↦ |X N i ω| ^ p) := by fun_prop
    refine (hbound N i hi).mono' hm'.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact abs_pow_le_one_add_fourth _ hp
  have hsq (N : ℕ) (i : ι) (hi : i ∈ s N) : Integrable (fun ω ↦ Y N i ω ^ 2) (μ N) := by
    simpa only [Y, mul_pow, sq_abs] using (habs N i hi 2 (by decide)).const_mul (coef N i ^ 2)
  have hV (N : ℕ) (i : ι) (hi : i ∈ s N) : (∫ ω, Y N i ω ^ 2 ∂(μ N)) = coef N i ^ 2 := by
    simp only [Y, mul_pow, integral_const_mul, hstd N i hi, mul_one]
  have hsmall3 : Tendsto (fun N ↦ ∑ i ∈ s N, ∫ ω, |Y N i ω| ^ 3 ∂(μ N)) atTop (𝓝 0) := by
    have hu : Tendsto (fun N ↦ ((1 + M) * |δ N|) * C) atTop (𝓝 0) := by
      simpa using (hδ.abs.const_mul (1 + M)).mul_const C
    refine squeeze_zero' (g0 := hu) (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun i _ ↦
      integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (Y N i ω)) 3) ?_
    filter_upwards [hrows] with N hN
    obtain ⟨hmax, hsum, hfour⟩ := hN
    calc
      _ ≤ ∑ i ∈ s N, ((1 + M) * |δ N|) * coef N i ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hthird : (∫ ω, |X N i ω| ^ 3 ∂(μ N)) ≤ 1 + M := by
          refine (integral_mono_of_nonneg ?_ (hbound N i hi) ?_).trans ?_
          · exact Eventually.of_forall fun ω ↦ pow_nonneg (abs_nonneg (X N i ω)) 3
          · exact Eventually.of_forall fun ω ↦ abs_pow_le_one_add_fourth (X N i ω) (by decide)
          · rw [integral_add (integrable_const _) (hint N i hi), integral_const]
            simpa using hfour i hi
        simp only [Y, abs_mul, mul_pow, integral_const_mul]
        calc
          _ ≤ |coef N i| ^ 3 * (1 + M) := mul_le_mul_of_nonneg_left hthird (by positivity)
          _ = ((1 + M) * |coef N i|) * coef N i ^ 2 := by
            rw [pow_succ' (|coef N i|) 2, sq_abs]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((hmax i hi).trans (le_abs_self _)) (by positivity)) (sq_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
  refine tendstoInDistribution_indep_sum_gaussian_of_moments s Y
    (fun N ↦ (hind N).comp (fun i x ↦ coef N i * x) (fun i ↦ measurable_const.mul measurable_id))
    (fun N i hi ↦ (hX N i hi).const_mul (coef N i)) ?_ hsq ?_ ?_ ?_ hsmall3 ?_
  · intro N i hi
    have hXi : Integrable (X N i) (μ N) := (habs N i hi 1 (by decide)).mono'
      (hX N i hi).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
    exact hXi.const_mul _
  · intro N i hi
    simpa only [Y, abs_mul, mul_pow] using (habs N i hi 3 (by decide)).const_mul (|coef N i| ^ 3)
  · intro N i hi
    simp only [Y, integral_const_mul, hmean N i hi, mul_zero]
  · have heq : (fun N ↦ ∑ i ∈ s N, (∫ ω, Y N i ω ^ 2 ∂(μ N)) / 2) =
        fun N ↦ (∑ i ∈ s N, coef N i ^ 2) / 2 := by
      funext N
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hV N i hi]
    rw [heq]
    exact hvar.div_const 2
  · have hlim : Tendsto (fun N ↦ (δ N ^ 2 / 4) * C) atTop (𝓝 0) := by
      simpa using ((hδ.pow 2).div_const 4).mul_const C
    refine squeeze_zero' (g0 := hlim) (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    filter_upwards [hrows] with N hN
    obtain ⟨hmax, hsum, _⟩ := hN
    calc
      _ ≤ ∑ i ∈ s N, (δ N ^ 2 / 4) * coef N i ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [hV N i hi]
        have hδi : coef N i ^ 2 ≤ δ N ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmax i hi) 2
        nlinarith [mul_nonneg (sq_nonneg (coef N i)) (sub_nonneg.2 hδi)]
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Joint convergence of weighted arrays follows by applying the scalar criterion to every
real projection. The law of the limit is specified by its Gaussian projections. -/
theorem tendstoInDistribution_weighted_indep_sum_gaussian_joint {ι Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure Ω} {ν : Measure Ω'} [∀ N, IsProbabilityMeasure (μ N)] [IsProbabilityMeasure ν]
    (s : ℕ → Finset ι) (X : ℕ → ι → Ω → ℝ) (coef : ℕ → ι → E)
    (hind : ∀ N, iIndepFun (X N) (μ N)) (hX : ∀ N i, i ∈ s N → Measurable (X N i))
    (hint : ∀ N i, i ∈ s N → Integrable (fun ω ↦ X N i ω ^ 4) (μ N))
    (hmean : ∀ N i, i ∈ s N → ∫ ω, X N i ω ∂(μ N) = 0)
    (hstd : ∀ N i, i ∈ s N → ∫ ω, X N i ω ^ 2 ∂(μ N) = 1)
    {M : ℝ} (hM : 0 ≤ M) {Y : Ω' → E} (hY : Measurable Y)
    (σ : E → ℝ≥0) (hGauss : ∀ t, HasLaw (fun ω ↦ inner ℝ (Y ω) t) (gaussianReal 0 (σ t)) ν)
    (hvar : ∀ t, Tendsto (fun N ↦ ∑ i ∈ s N, (inner ℝ (coef N i) t) ^ 2) atTop (𝓝 (σ t : ℝ)))
    (hrows : ∀ t : E, ∃ (C : ℝ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, (∀ i ∈ s N, |(inner ℝ (coef N i) t)| ≤ δ N) ∧
        (∑ i ∈ s N, (inner ℝ (coef N i) t) ^ 2) ≤ C ∧ ∀ i ∈ s N, ∫ ω, X N i ω ^ 4 ∂(μ N) ≤ M) :
    TendstoInDistribution (fun N ω ↦ ∑ i ∈ s N, X N i ω • coef N i) atTop Y μ ν := by
  have hvec (N : ℕ) : AEMeasurable (fun ω ↦ ∑ i ∈ s N, X N i ω • coef N i) (μ N) :=
    Finset.aemeasurable_fun_sum _ fun i hi ↦ ((hX N i hi).smul measurable_const).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hvec hY.aemeasurable fun t ↦ ?_
  obtain ⟨C, δ, hδ, hbound⟩ := hrows t
  have h := (tendstoInDistribution_weighted_indep_sum_gaussian s X
    (fun N i ↦ (inner ℝ (coef N i) t)) hind hX hint hmean hstd hM δ hδ (hvar t) hbound).tendsto_charFun 1
  simp_rw [charFun_map_eq_charFun_map_inner_one (hvec _) t,
    charFun_map_eq_charFun_map_inner_one hY.aemeasurable t, (hGauss t).map_eq,
    Measure.map_id] at h ⊢
  simpa only [sum_inner, real_inner_smul_left, mul_comm] using h

end HalfSpaceKPZ.Polymer
