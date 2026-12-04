module

public import HalfSpaceKPZ.Probability.GaussianAffineMoment
public import HalfSpaceKPZ.Probability.GaussianField

/-! # Higher moments of finite homogeneous Gaussian chaoses -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace HalfSpaceKPZ

/-- Orthogonal unit white-noise tests give independent standard Gaussian
coordinates. -/
theorem hasLaw_whiteNoiseIntegral_orthonormal {n : ℕ} (f : Fin n → NoiseTests)
    (hf : Orthonormal ℝ f) :
    HasLaw (fun ω j ↦ whiteNoiseIntegral (f j) ω) (gaussianVectorLaw n) whiteNoiseLaw := by
  have hi := GaussianField.iIndepFun_coordinate_of_inner_eq_zero
    (id : NoiseTests → NoiseTests) (K := fun _ : Fin n ↦ Unit) (fun j _ ↦ f j)
    (fun i j hij _ _ ↦ hf.inner_eq_zero hij)
  have hraw := hi.comp (fun _ h ↦ h ()) (fun _ ↦ measurable_pi_apply ())
  have hind : iIndepFun (fun j ω ↦ whiteNoiseIntegral (f j) ω) whiteNoiseLaw :=
    hraw.congr fun j ↦ (coeFn_whiteNoiseIntegral (f j)).symm
  have hLaw (j : Fin n) :
      HasLaw (⇑(whiteNoiseIntegral (f j))) (gaussianReal 0 1) whiteNoiseLaw := by
    simpa only [real_inner_self_eq_norm_sq, hf.norm_eq_one j, one_pow, Real.toNNReal_one] using
      hasLaw_whiteNoiseIntegral (f j)
  exact hind.hasLaw_pi hLaw

/-- A finite sum of square-free monomials in orthonormal white-noise
coordinates has higher moments bounded by its second moment, with an
exponential cost in the common degree. -/
theorem exists_integrable_and_integral_whiteNoise_squareFree_evenPow_le (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {J : Type*} (T : Finset J) (n d : ℕ) (f : Fin n → NoiseTests),
      Orthonormal ℝ f → ∀ (s : J → Finset (Fin n)) (a : J → ℝ),
      (∀ j ∈ T, a j ≠ 0 → (s j).card = d) →
      Integrable (fun ω ↦ (∑ j ∈ T, a j * ∏ i ∈ s j, whiteNoiseIntegral (f i) ω) ^ (2*m)) whiteNoiseLaw ∧
      (∫ ω, (∑ j ∈ T, a j * ∏ i ∈ s j, whiteNoiseIntegral (f i) ω) ^ (2*m) ∂whiteNoiseLaw) ≤
        (C ^ d * ∫ ω, (∑ j ∈ T, a j * ∏ i ∈ s j, whiteNoiseIntegral (f i) ω) ^ 2 ∂whiteNoiseLaw) ^ m := by
  obtain ⟨C, hC, hG⟩ := exists_integral_affine_standardGaussian_pow_le m
  refine ⟨C,hC,?_⟩
  intro J T n d f hf s a hs
  obtain ⟨c,hc,he⟩ := GaussianMultiaffine.exists_eval_eq_sum_prod T n d s a hs
  let W (ω : NoiseTests → ℝ) (j : Fin n) := whiteNoiseIntegral (f j) ω
  have hW := hasLaw_whiteNoiseIntegral_orthonormal f hf
  have hGauss := GaussianMultiaffine.integrable_and_integral_evenPow_le hm (zero_le_one.trans hC) hG n c
  constructor
  · have hφ := (GaussianMultiaffine.measurable_eval n c).pow_const (2*m)
    have hInt : Integrable (fun z ↦ (GaussianMultiaffine.eval n c z) ^ (2*m)) (Measure.map W whiteNoiseLaw) := by
      rw [hW.map_eq]
      exact hGauss.1
    have hcomp := (integrable_map_measure hφ.aestronglyMeasurable hW.aemeasurable).mp hInt
    change Integrable (fun ω ↦ (GaussianMultiaffine.eval n c (W ω)) ^ (2*m)) whiteNoiseLaw at hcomp
    simpa only [he] using hcomp
  have hInt (k : ℕ) :
      (∫ ω, (∑ j ∈ T, a j * ∏ i ∈ s j, W ω i) ^ k ∂whiteNoiseLaw) =
        ∫ z, (GaussianMultiaffine.eval n c z)^k ∂gaussianVectorLaw n := by
    have hEval : (fun ω ↦ (∑ j ∈ T, a j * ∏ i ∈ s j, W ω i)^k) =
        fun ω ↦ (GaussianMultiaffine.eval n c (W ω))^k :=
      funext fun ω ↦ congrArg (· ^ k) (he (W ω)).symm
    rw [hEval, ← integral_map hW.aemeasurable
      ((GaussianMultiaffine.measurable_eval n c).pow_const k).aestronglyMeasurable, hW.map_eq]
  change (∫ ω, (∑ j ∈ T, a j * ∏ i ∈ s j, W ω i) ^ (2*m) ∂whiteNoiseLaw) ≤
        (C ^ d * ∫ ω, (∑ j ∈ T, a j * ∏ i ∈ s j, W ω i) ^ 2 ∂whiteNoiseLaw) ^ m
  rw [hInt, hInt]
  rw [GaussianMultiaffine.integral_sq_eq_weightedSq_one, ← GaussianMultiaffine.weightedSq_eq_of_homogeneous C n d c hc]
  exact hGauss.2

end HalfSpaceKPZ
