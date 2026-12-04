module

public import HalfSpaceKPZ.Probability.GaussianField
public import Mathlib.MeasureTheory.Group.Prod

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Reindexing and space-time symmetries of white noise -/

public section

open MeasureTheory ProbabilityTheory
open scoped Classical InnerProductSpace ProbabilityTheory

namespace HalfSpaceKPZ.GaussianField

variable {I J H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem map_finiteCoordinates (v : I → H) (w : J → K) (e : J → I)
    (he : ∀ i j, ⟪v (e i), v (e j)⟫_ℝ = ⟪w i, w j⟫_ℝ) (s : Finset J) :
    (law v).map (fun ω (j : s) ↦ ω (e j)) = finiteLaw w s := by
  let q : (I → ℝ) → (s → ℝ) := fun ω j ↦ ω (e j)
  let Q : (I → ℝ) → EuclideanSpace ℝ s := fun ω ↦ WithLp.toLp 2 (q ω)
  have hQ : HasGaussianLaw Q (law v) :=
    (((isGaussianProcess_coordinate v).comp_right e).hasGaussianLaw s).map_equiv
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : s ↦ ℝ)).symm
  have hG : IsGaussian ((law v).map Q) := hQ.isGaussian_map
  have hmap : (law v).map Q = multivariateGaussian 0 (covarianceMatrix w s) := by
    apply IsGaussian.ext
    · change (∫ x, x ∂(law v).map Q) = ∫ x, x ∂multivariateGaussian 0 (covarianceMatrix w s)
      rw [integral_id_multivariateGaussian]
      ext i
      have hint := ContinuousLinearMap.integral_comp_id_comm
        (IsGaussian.integrable_id (μ := (law v).map Q)) (EuclideanSpace.proj i)
      change (∫ x, x i ∂(law v).map Q) = (∫ x, x ∂(law v).map Q) i at hint
      rw [← hint, integral_map hQ.aemeasurable
        (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ s ↦ x i) ((law v).map Q) from
          (EuclideanSpace.proj i).continuous.measurable.aestronglyMeasurable)]
      exact integral_coordinate v (e i)
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun s ℝ).toBasis fun i j ↦ ?_
      have hproj (k : s) : (fun x : EuclideanSpace ℝ s ↦
          ⟪(EuclideanSpace.basisFun s ℝ).toBasis k, x⟫_ℝ) = fun x ↦ x k := by
        ext
        simp [PiLp.inner_apply]
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covarianceBilin_apply_eq_cov, hproj, hproj,
        covariance_map_fun (X := fun x ↦ x i) (Y := fun x ↦ x j)
          (EuclideanSpace.proj i).continuous.measurable.aestronglyMeasurable
          (EuclideanSpace.proj j).continuous.measurable.aestronglyMeasurable hQ.aemeasurable,
        covariance_eval_multivariateGaussian (covarianceMatrix_posSemidef w s)]
      exact (covariance_coordinate v (e i) (e j)).trans (he i j)
      all_goals exact IsGaussian.memLp_two_id
  have hq : Measurable q := Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  rw [finiteLaw, ← hmap, Measure.map_map]
  · rfl
  · exact (MeasurableEquiv.toLp 2 (s → ℝ)).symm.measurable
  · exact (MeasurableEquiv.toLp 2 (s → ℝ)).measurable.comp hq

/-- Reindexing the canonical field by vectors with the same Gram covariances
preserves the full cylinder law. The reindexing need not be surjective. -/
theorem map_coordinates (v : I → H) (w : J → K) (e : J → I)
    (he : ∀ i j, ⟪v (e i), v (e j)⟫_ℝ = ⟪w i, w j⟫_ℝ) :
    (law v).map (fun ω j ↦ ω (e j)) = law w := by
  refine IsProjectiveLimit.unique ?_ (isProjectiveLimit_law w)
  intro s
  rw [Measure.map_map]
  · exact map_finiteCoordinates v w e he s
  · exact s.measurable_restrict
  · exact Measurable.of_eval fun j ↦ measurable_pi_apply (e j)

end HalfSpaceKPZ.GaussianField

namespace HalfSpaceKPZ

/-- The white-noise law is unchanged by a measure-preserving change of the
space-time argument of every test function. -/
theorem map_whiteNoiseLaw_compMeasurePreserving {e : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) :
    whiteNoiseLaw.map (fun ω (f : NoiseTests) ↦ ω (Lp.compMeasurePreserving e he f)) =
      whiteNoiseLaw := by
  have hinner (f g : NoiseTests) :
      ⟪Lp.compMeasurePreserving e he f, Lp.compMeasurePreserving e he g⟫_ℝ = ⟪f, g⟫_ℝ :=
    (Lp.compMeasurePreservingₗᵢ ℝ e he).inner_map_map f g
  exact GaussianField.map_coordinates id id (Lp.compMeasurePreserving e he) hinner

/-- A measurable time-dependent spatial shear preserves space-time Lebesgue measure. -/
theorem measurePreserving_spaceShear {a : ℝ → ℝ} (ha : Measurable a) :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1 + a z.2, z.2)) volume volume := by
  have h : MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1, z.2 + a z.1))
      (volume.prod volume) (volume.prod volume) := by
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun r x ↦ x + a r)
    · exact measurable_snd.add (ha.comp measurable_fst)
    · exact ae_of_all _ fun r ↦ (measurePreserving_add_right (volume : Measure ℝ) (a r)).map_eq
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

/-- Spatial and temporal translations preserve the Lebesgue control measure. -/
theorem measurePreserving_spaceTimeTranslate (a b : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1 + a, z.2 + b)) volume volume :=
  (measurePreserving_add_right (volume : Measure ℝ) a).prod
    (measurePreserving_add_right (volume : Measure ℝ) b)

/-- Reflection in space preserves the Lebesgue control measure. -/
theorem measurePreserving_spaceReflect :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (-z.1, z.2)) volume volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure ℝ))

/-- Time reversal preserves the Lebesgue control measure. -/
theorem measurePreserving_timeReflect :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1, -z.2)) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

/-- Extend a test against restricted volume by zero to a full-space test. -/
noncomputable def extendNoiseTest {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (f : Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict S)) : NoiseTests :=
  ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp f)).toLp
    (S.indicator (⇑f))

private theorem coeFn_extendNoiseTest {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (f : Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict S)) :
    extendNoiseTest hS f =ᵐ[volume] S.indicator (⇑f) :=
  MemLp.coeFn_toLp _

/-- The zero extension preserves all covariances. -/
theorem inner_extendNoiseTest {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (f g : Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict S)) :
    ⟪extendNoiseTest hS f, extendNoiseTest hS g⟫_ℝ = ⟪f, g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [coeFn_extendNoiseTest hS f, coeFn_extendNoiseTest hS g] with z hf hg
  change ⟪extendNoiseTest hS f z, extendNoiseTest hS g z⟫_ℝ =
    S.indicator (fun w ↦ ⟪f w, g w⟫_ℝ) z
  rw [hf, hg]
  by_cases hz : z ∈ S <;> simp [hz]

/-- Restricting the common white noise by zero extension produces white noise with
the restricted Lebesgue control measure. This applies to the half-space and to each time slab. -/
theorem map_whiteNoiseLaw_restrict {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    whiteNoiseLaw.map (fun ω (f : Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict S)) ↦
      ω (extendNoiseTest hS f)) = GaussianField.law id :=
  GaussianField.map_coordinates id id (extendNoiseTest hS) (inner_extendNoiseTest hS)

end HalfSpaceKPZ
