module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic.Ring

/-! # Centered Gaussian fields with prescribed Gram covariance

The sample space carries the cylinder sigma algebra. Covariances determine the marginal law
on every finite list of test functions. Specializing the indices to the real `L²` of
space-time gives a common white-noise space.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Classical InnerProductSpace ProbabilityTheory

namespace HalfSpaceKPZ.GaussianField

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The covariance of the Gaussian coordinates indexed by a finite set of vectors. -/
@[expose] def covarianceMatrix (v : I → H) (s : Finset I) : Matrix s s ℝ :=
  Matrix.gram ℝ (fun i : s ↦ v i)

theorem covarianceMatrix_posSemidef (v : I → H) (s : Finset I) :
    (covarianceMatrix v s).PosSemidef :=
  Matrix.posSemidef_gram ℝ _

/-- The finite-dimensional centered Gaussian law, represented on ordinary real tuples
so that the coordinate projections are the maps in Kolmogorov extension. -/
@[expose] noncomputable def finiteLaw (v : I → H) (s : Finset I) : Measure (s → ℝ) :=
  (multivariateGaussian 0 (covarianceMatrix v s)).map
    (MeasurableEquiv.toLp 2 (s → ℝ)).symm

theorem measurePreserving_ofLp_finiteLaw (v : I → H) (s : Finset I) :
    MeasurePreserving WithLp.ofLp (multivariateGaussian 0 (covarianceMatrix v s))
      (finiteLaw v s) :=
  ⟨(MeasurableEquiv.toLp 2 (s → ℝ)).symm.measurable, rfl⟩

instance (v : I → H) (s : Finset I) : IsProbabilityMeasure (finiteLaw v s) :=
  inferInstanceAs (IsProbabilityMeasure
    ((multivariateGaussian 0 (covarianceMatrix v s)).map
      (MeasurableEquiv.toLp 2 (s → ℝ)).symm))

instance (v : I → H) (s : Finset I) : IsGaussian (finiteLaw v s) := by
  change IsGaussian ((multivariateGaussian 0 (covarianceMatrix v s)).map
    (WithLp.linearEquiv 2 ℝ (s → ℝ)).toContinuousLinearEquiv)
  infer_instance

theorem isProjectiveMeasureFamily_finiteLaw (v : I → H) :
    IsProjectiveMeasureFamily (α := fun _ : I ↦ ℝ) (finiteLaw v) := by
  classical
  intro s r hrs
  nth_rw 2 [finiteLaw]
  rw [Measure.map_map]
  · have hsub : (covarianceMatrix v s).submatrix
        (fun i : r ↦ ⟨i.val, hrs i.property⟩)
        (fun i : r ↦ ⟨i.val, hrs i.property⟩) = covarianceMatrix v r := rfl
    have hrestrict := measurePreserving_restrict₂_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ s)) (covarianceMatrix_posSemidef v s) hrs
    rw [map_zero, hsub] at hrestrict
    exact ((measurePreserving_ofLp_finiteLaw v r).comp hrestrict).map_eq.symm
  · exact Finset.measurable_restrict₂ _
  · exact (MeasurableEquiv.toLp 2 (s → ℝ)).symm.measurable

/-- The probability law of the field indexed by the given vectors. -/
noncomputable def law (v : I → H) : Measure (I → ℝ) :=
  projectiveLimit (finiteLaw v) (isProjectiveMeasureFamily_finiteLaw v)

instance (v : I → H) : IsProbabilityMeasure (law v) :=
  isProbabilityMeasure_projectiveLimit (isProjectiveMeasureFamily_finiteLaw v)

theorem isProjectiveLimit_law (v : I → H) :
    IsProjectiveLimit (α := fun _ : I ↦ ℝ) (law v) (finiteLaw v) :=
  isProjectiveLimit_projectiveLimit (isProjectiveMeasureFamily_finiteLaw v)

/-- The coordinate process on the canonical Gaussian field space. -/
@[expose] def coordinate (i : I) (ω : I → ℝ) : ℝ := ω i

theorem isGaussianProcess_coordinate (v : I → H) :
    IsGaussianProcess coordinate (law v) where
  hasGaussianLaw s := by
    refine ⟨s.measurable_restrict.aemeasurable, ?_⟩
    change IsGaussian ((law v).map s.restrict)
    rw [isProjectiveLimit_law v s]
    infer_instance

theorem covariance_finiteLaw (v : I → H) (s : Finset I) (i j : s) :
    cov[fun x ↦ x i, fun x ↦ x j; finiteLaw v s] = ⟪v i, v j⟫_ℝ := by
  rw [finiteLaw, covariance_map_fun
    (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable
    (MeasurableEquiv.toLp 2 (s → ℝ)).symm.measurable.aemeasurable]
  exact covariance_eval_multivariateGaussian (covarianceMatrix_posSemidef v s) i j

theorem covariance_coordinate (v : I → H) (i j : I) :
    cov[coordinate i, coordinate j; law v] = ⟪v i, v j⟫_ℝ := by
  classical
  let s : Finset I := {i, j}
  let is : s := ⟨i, by simp [s]⟩
  let js : s := ⟨j, by simp [s]⟩
  have h := covariance_map_fun
    (μ := law v) (Z := (s.restrict : (I → ℝ) → (s → ℝ)))
    (measurable_pi_apply is).aestronglyMeasurable
    (measurable_pi_apply js).aestronglyMeasurable
    s.measurable_restrict.aemeasurable
  rw [isProjectiveLimit_law] at h
  exact h.symm.trans (covariance_finiteLaw v s is js)

theorem hasLaw_coordinate (v : I → H) (i : I) :
    HasLaw (coordinate i) (gaussianReal 0 (⟪v i, v i⟫_ℝ).toNNReal) (law v) := by
  classical
  let s : Finset I := {i}
  let j : s := ⟨i, Finset.mem_singleton_self _⟩
  have hre : MeasurePreserving (s.restrict : (I → ℝ) → (s → ℝ)) (law v) (finiteLaw v s) :=
    ⟨s.measurable_restrict, isProjectiveLimit_law v s⟩
  have hev : MeasurePreserving (fun x : s → ℝ ↦ x j) (finiteLaw v s)
      (gaussianReal 0 (⟪v i, v i⟫_ℝ).toNNReal) := by
    refine ⟨measurable_pi_apply j, ?_⟩
    rw [finiteLaw, Measure.map_map]
    · simpa [Function.comp_def, covarianceMatrix, Matrix.gram_apply] using
        (measurePreserving_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ s)) (covarianceMatrix_posSemidef v s) (i := j)).map_eq
    · exact measurable_pi_apply j
    · exact (MeasurableEquiv.toLp 2 (s → ℝ)).symm.measurable
  exact (hev.comp hre).hasLaw

theorem integral_coordinate (v : I → H) (i : I) :
    ∫ ω, coordinate i ω ∂law v = 0 := by
  rw [(hasLaw_coordinate v i).integral_eq, integral_id_gaussianReal]

theorem memLp_coordinate (v : I → H) (i : I) : MemLp (coordinate i) 2 (law v) :=
  ((isGaussianProcess_coordinate v).hasGaussianLaw_eval i).memLp_two

/-- A Gaussian coordinate as a square-integrable random variable, modulo equality
almost surely. -/
noncomputable def coordinateL2 (v : I → H) (i : I) : Lp ℝ 2 (law v) :=
  (memLp_coordinate v i).toLp (coordinate i)

theorem coeFn_coordinateL2 (v : I → H) (i : I) :
    coordinateL2 v i =ᵐ[law v] coordinate i :=
  (memLp_coordinate v i).coeFn_toLp

theorem inner_coordinateL2 (v : I → H) (i j : I) :
    ⟪coordinateL2 v i, coordinateL2 v j⟫_ℝ = ⟪v i, v j⟫_ℝ := by
  rw [L2.inner_def, ← covariance_coordinate v i j,
    covariance_eq_sub (memLp_coordinate v i) (memLp_coordinate v j),
    integral_coordinate, zero_mul, sub_zero]
  apply integral_congr_ae
  filter_upwards [coeFn_coordinateL2 v i, coeFn_coordinateL2 v j] with ω hi hj
  simp [hi, hj, mul_comm, Pi.mul_apply]

section Isonormal

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The first Wiener integral for the canonical Gaussian field on an inner product space. -/
noncomputable def isonormalIntegral : H →ₗᵢ[ℝ] Lp ℝ 2 (law (id : H → H)) where
  toFun := coordinateL2 id
  map_add' f g := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_coordinateL2, id_eq]
    ring
  map_smul' c f := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_coordinateL2, id_eq, RingHom.id_apply]
    ring
  norm_map' f := by
    have h : ‖coordinateL2 (id : H → H) f‖ ^ 2 = ‖f‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq, id_eq] using
        (inner_coordinateL2 (id : H → H) f f)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Isonormal

/-- Gaussian coordinate families with orthogonal indexing vectors are independent.
The type of each family may be different, including infinite sets of supported tests. -/
theorem iIndepFun_coordinate_of_inner_eq_zero {J : Type*} {K : J → Type*}
    (v : I → H) (labels : ∀ j, K j → I)
    (h : ∀ i j, i ≠ j → ∀ x y, ⟪v (labels i x), v (labels j y)⟫_ℝ = 0) :
    iIndepFun (fun j ω k ↦ coordinate (labels j k) ω) (law v) := by
  have hGaussian := (isGaussianProcess_coordinate v).comp_right
    (fun p : Σ j, K j ↦ labels p.1 p.2)
  exact hGaussian.iIndepFun_of_covariance_eq_zero
    (fun j k ↦ (measurable_pi_apply (labels j k)).aemeasurable) (by
      intro i j hij x y
      rw [covariance_coordinate, h i j hij x y])

end HalfSpaceKPZ.GaussianField

namespace HalfSpaceKPZ

/-- Real square-integrable test functions on space-time with Lebesgue control measure. -/
noncomputable abbrev NoiseTests := Lp ℝ 2 (volume : Measure (ℝ × ℝ))

/-- The canonical law of space-time white noise on the real `L²` test functions. -/
@[expose] noncomputable def whiteNoiseLaw : Measure (NoiseTests → ℝ) :=
  GaussianField.law (id : NoiseTests → NoiseTests)

instance : IsProbabilityMeasure whiteNoiseLaw :=
  inferInstanceAs (IsProbabilityMeasure (GaussianField.law (id : NoiseTests → NoiseTests)))

/-- Integration of deterministic square-integrable functions against space-time white noise. -/
noncomputable def whiteNoiseIntegral : NoiseTests →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  GaussianField.isonormalIntegral NoiseTests

theorem inner_whiteNoiseIntegral (f g : NoiseTests) :
    ⟪whiteNoiseIntegral f, whiteNoiseIntegral g⟫_ℝ = ⟪f, g⟫_ℝ :=
  GaussianField.inner_coordinateL2 id f g

theorem integral_whiteNoiseIntegral (f : NoiseTests) :
    ∫ ω, whiteNoiseIntegral f ω ∂whiteNoiseLaw = 0 := by
  exact (integral_congr_ae (GaussianField.coeFn_coordinateL2 id f)).trans
    (GaussianField.integral_coordinate id f)

theorem coeFn_whiteNoiseIntegral (f : NoiseTests) :
    ⇑(whiteNoiseIntegral f) =ᵐ[whiteNoiseLaw] fun ω ↦ ω f :=
  GaussianField.coeFn_coordinateL2 id f

theorem hasLaw_whiteNoiseIntegral (f : NoiseTests) :
    HasLaw (⇑(whiteNoiseIntegral f)) (gaussianReal 0 (⟪f, f⟫_ℝ).toNNReal) whiteNoiseLaw :=
  (GaussianField.hasLaw_coordinate (id : NoiseTests → NoiseTests) f).congr
    (GaussianField.coeFn_coordinateL2 id f)

/-- Tests vanishing almost everywhere outside a set. A time slab is obtained by taking
the set to be the inverse image of a time interval under the second coordinate. -/
abbrev SupportedTests (S : Set (ℝ × ℝ)) :=
  {f : NoiseTests // ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∉ S → f z = 0}

theorem inner_eq_zero_of_disjoint_support {S T : Set (ℝ × ℝ)} (h : Disjoint S T)
    (f : SupportedTests S) (g : SupportedTests T) : ⟪f.val, g.val⟫_ℝ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [f.property, g.property] with z hf hg
  by_cases hz : z ∈ S
  · have hz' : z ∉ T := fun hzt ↦ Set.disjoint_left.mp h hz hzt
    simp only [hg hz', inner_zero_right, Pi.zero_apply]
  · simp only [hf hz, inner_zero_left, Pi.zero_apply]

/-- The white-noise restrictions to any pairwise disjoint family of sets
are independent, jointly over all square-integrable tests supported there. -/
theorem iIndepFun_whiteNoise_of_disjoint {J : Type*} (S : J → Set (ℝ × ℝ))
    (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    iIndepFun (fun j (ω : NoiseTests → ℝ) (f : SupportedTests (S j)) ↦ ω f.val)
      whiteNoiseLaw :=
  GaussianField.iIndepFun_coordinate_of_inner_eq_zero id (fun _ f ↦ f.val)
    (fun _ _ hij f g ↦ inner_eq_zero_of_disjoint_support (hS hij) f g)

end HalfSpaceKPZ
