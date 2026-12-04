module

public import HalfSpaceKPZ.Probability.GaussianRotation
public import HalfSpaceKPZ.Probability.WickLowerBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Moment identities for finite Gaussian Wick partitions -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators

namespace HalfSpaceKPZ

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A Wick exponential at a finite-dimensional Gaussian argument. -/
@[expose] def gaussianWickWeight (f x : E) : ℝ := Real.exp (⟪f,x⟫_ℝ - ‖f‖^2/2)

theorem integrable_and_integral_gaussianWickWeight (f : E) :
    Integrable (gaussianWickWeight f) (stdGaussian E) ∧
      (∫ x, gaussianWickWeight f x ∂stdGaussian E) = 1 := by
  have h := integrable_and_integral_exp_stdGaussian_inner f 1
  have he : gaussianWickWeight f = fun x ↦ Real.exp (-‖f‖^2/2) * Real.exp (1 * ⟪f,x⟫_ℝ) := by
    funext x
    rw [gaussianWickWeight, ← Real.exp_add]
    congr 1
    ring
  rw [he, integral_const_mul, h.2, ← Real.exp_add]
  refine ⟨h.1.const_mul _,?_⟩
  rw [show -‖f‖^2/2 + (1:ℝ)^2*‖f‖^2/2 = 0 by ring, Real.exp_zero]

theorem integrable_and_integral_gaussianWickWeight_mul (f g : E) :
    Integrable (fun x ↦ gaussianWickWeight f x * gaussianWickWeight g x) (stdGaussian E) ∧
      (∫ x, gaussianWickWeight f x * gaussianWickWeight g x ∂stdGaussian E) =
        Real.exp ⟪f,g⟫_ℝ := by
  have h := integrable_and_integral_gaussianWickWeight (f+g)
  have he : (fun x ↦ gaussianWickWeight f x * gaussianWickWeight g x) =
      fun x ↦ Real.exp ⟪f,g⟫_ℝ * gaussianWickWeight (f+g) x := by
    funext x
    rw [gaussianWickWeight, gaussianWickWeight, gaussianWickWeight, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [inner_add_left, norm_add_sq_real]
    ring
  rw [he, integral_const_mul, h.2, mul_one]
  exact ⟨h.1.const_mul _,rfl⟩

/-- The unnormalized mean of the test under the Wick weights. -/
@[expose] def finiteWickGradient (m : J → ℝ) (f : J → E) (x : E) : E :=
  ∑ j, (m j * gaussianWickWeight (f j) x) • f j

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem continuous_finiteWickPartition (m : J → ℝ) (f : J → E) :
    Continuous (finiteWickPartition m f) := by
  unfold finiteWickPartition
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem continuous_finiteWickGradient (m : J → ℝ) (f : J → E) :
    Continuous (finiteWickGradient m f) := by
  unfold finiteWickGradient gaussianWickWeight
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem finiteWickPartition_smul_wickPartitionMeanTest (m : J → ℝ) (f : J → E) (x : E)
    (h : finiteWickPartition m f x ≠ 0) :
    finiteWickPartition m f x • wickPartitionMeanTest m f x = finiteWickGradient m f x := by
  rw [wickPartitionMeanTest, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, mul_comm (finiteWickPartition m f x), div_mul_cancel₀ _ h]
  rfl

theorem integral_finiteWickPartition (m : J → ℝ) (f : J → E) :
    (∫ x, finiteWickPartition m f x ∂stdGaussian E) = ∑ j, m j := by
  change (∫ x, ∑ j, m j * gaussianWickWeight (f j) x ∂stdGaussian E) = _
  rw [integral_finsetSum _ (fun j _ ↦ (integrable_and_integral_gaussianWickWeight (f j)).1.const_mul _)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul,
    (integrable_and_integral_gaussianWickWeight (f j)).2, mul_one]

omit [Fintype J] in
private theorem integrable_finiteWickWeightPair (m : J → ℝ) (f : J → E) (i j : J) (c : ℝ) :
    Integrable (fun x ↦ c * ((m i * gaussianWickWeight (f i) x) *
      (m j * gaussianWickWeight (f j) x))) (stdGaussian E) := by
  convert ((integrable_and_integral_gaussianWickWeight_mul (f i) (f j)).1.const_mul
    (c * m i * m j)) using 1
  funext x
  ring

theorem integrable_and_integral_sq_finiteWickPartition (m : J → ℝ) (f : J → E) :
    Integrable (fun x ↦ finiteWickPartition m f x ^ 2) (stdGaussian E) ∧
      (∫ x, finiteWickPartition m f x ^ 2 ∂stdGaussian E) =
        ∑ i, ∑ j, m i * m j * Real.exp ⟪f i,f j⟫_ℝ := by
  let F (i j : J) (x : E) :=
    (m i * gaussianWickWeight (f i) x) * (m j * gaussianWickWeight (f j) x)
  have hF (i j : J) : Integrable (F i j) (stdGaussian E) := by
    simpa only [F,one_mul] using integrable_finiteWickWeightPair m f i j 1
  have he : (fun x ↦ finiteWickPartition m f x ^ 2) = fun x ↦ ∑ i, ∑ j, F i j x := by
    funext x
    change (∑ j, m j * gaussianWickWeight (f j) x)^2 = _
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum, F]
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hF i j,?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hF i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ ↦ hF i j]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ x, (m i * gaussianWickWeight (f i) x) * (m j * gaussianWickWeight (f j) x) ∂stdGaussian E) = _
  simp_rw [mul_mul_mul_comm (m i) _ (m j) _, integral_const_mul,
    (integrable_and_integral_gaussianWickWeight_mul (f i) (f j)).2]

/-- The second moment of the unnormalized mean test is the weighted
exponential of the overlap multiplied by the overlap itself. -/
theorem integrable_and_integral_sq_finiteWickGradient (m : J → ℝ) (f : J → E) :
    Integrable (fun x ↦ ‖finiteWickGradient m f x‖ ^ 2) (stdGaussian E) ∧
      (∫ x, ‖finiteWickGradient m f x‖ ^ 2 ∂stdGaussian E) =
        ∑ i, ∑ j, m i * m j * (⟪f i,f j⟫_ℝ * Real.exp ⟪f i,f j⟫_ℝ) := by
  let F (i j : J) (x : E) := ⟪f i,f j⟫_ℝ *
    ((m i * gaussianWickWeight (f i) x) * (m j * gaussianWickWeight (f j) x))
  have hF (i j : J) : Integrable (F i j) (stdGaussian E) :=
    integrable_finiteWickWeightPair m f i j _
  have he : (fun x ↦ ‖finiteWickGradient m f x‖ ^ 2) = fun x ↦ ∑ i, ∑ j, F i j x := by
    funext x
    rw [← real_inner_self_eq_norm_sq]
    simp only [finiteWickGradient, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [F, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (f j) (f i)]
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hF i j,?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hF i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ ↦ hF i j]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ x, ⟪f i,f j⟫_ℝ * ((m i * gaussianWickWeight (f i) x) *
    (m j * gaussianWickWeight (f j) x)) ∂stdGaussian E) = _
  simp_rw [mul_mul_mul_comm (m i) _ (m j) _, integral_const_mul,
    (integrable_and_integral_gaussianWickWeight_mul (f i) (f j)).2]
  ring

/-- The overlap-weighted moment is controlled by the second moment at
noise strength `√2`. This inequality also allows negative overlaps. -/
theorem integral_sq_finiteWickGradient_le (m : J → ℝ) (f : J → E) (hm : ∀ j, 0 ≤ m j) :
    (∫ x, ‖finiteWickGradient m f x‖ ^ 2 ∂stdGaussian E) ≤
      ∫ x, finiteWickPartition m (fun j ↦ √(2:ℝ) • f j) x ^ 2 ∂stdGaussian E := by
  rw [(integrable_and_integral_sq_finiteWickGradient m f).2,
    (integrable_and_integral_sq_finiteWickPartition m _).2]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hm i) (hm j))
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
    Real.sq_sqrt (by norm_num), two_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    (Real.exp_nonneg _)

end HalfSpaceKPZ
