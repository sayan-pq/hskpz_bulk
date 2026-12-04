module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Orthogonal rotations of independent standard Gaussians -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace

namespace HalfSpaceKPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rotate a pair of vectors by the same angle in every coordinate plane.
The second coordinate is the tangent to the first as the angle varies. -/
@[expose] def gaussianPairRotate (t : ℝ) (x : E × E) : E × E :=
  (Real.cos t • x.1 + Real.sin t • x.2, -Real.sin t • x.1 + Real.cos t • x.2)

theorem continuous_gaussianPairRotate : Continuous
    (fun q : ℝ × (E × E) ↦ gaussianPairRotate q.1 q.2) := by
  unfold gaussianPairRotate
  fun_prop

private theorem gaussianPairRotate_neg_cancel (t : ℝ) (x : E × E) :
    gaussianPairRotate (-t) (gaussianPairRotate t x) = x := by
  apply Prod.ext
  · simp only [gaussianPairRotate, Real.cos_neg, Real.sin_neg]
    have h : Real.cos t * Real.cos t + -Real.sin t * -Real.sin t = 1 := by
      nlinarith only [Real.sin_sq_add_cos_sq t]
    linear_combination (norm := module) (h • x.1)
  · simp only [gaussianPairRotate, Real.cos_neg, Real.sin_neg]
    have h : -(-Real.sin t) * Real.sin t + Real.cos t * Real.cos t = 1 := by
      nlinarith only [Real.sin_sq_add_cos_sq t]
    linear_combination (norm := module) (h • x.2)

private def gaussianPairRotateIsometry (t : ℝ) :
    WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) :=
  LinearEquiv.isometryOfInner
    { toFun := fun x ↦ toLp 2 (gaussianPairRotate t (ofLp x))
      invFun := fun x ↦ toLp 2 (gaussianPairRotate (-t) (ofLp x))
      left_inv := fun x ↦ congrArg (toLp 2) (gaussianPairRotate_neg_cancel t (ofLp x))
      right_inv := fun x ↦ by
        have h := gaussianPairRotate_neg_cancel (-t) (ofLp x)
        simpa only [neg_neg] using congrArg (toLp 2) h
      map_add' := fun x y ↦ by
        apply (WithLp.equiv 2 (E × E)).injective
        change gaussianPairRotate t (ofLp (x+y)) =
          ofLp (toLp 2 (gaussianPairRotate t (ofLp x)) + toLp 2 (gaussianPairRotate t (ofLp y)))
        apply Prod.ext <;> simp only [ofLp_add, Prod.fst_add,
          Prod.snd_add, gaussianPairRotate] <;> module
      map_smul' := fun c x ↦ by
        apply (WithLp.equiv 2 (E × E)).injective
        change gaussianPairRotate t (ofLp (c • x)) =
          ofLp (c • toLp 2 (gaussianPairRotate t (ofLp x)))
        apply Prod.ext <;> simp only [ofLp_smul,
          Prod.smul_fst, Prod.smul_snd, gaussianPairRotate] <;> module }
    (fun x y ↦ by
      simp only [WithLp.prod_inner_apply]
      change ⟪(gaussianPairRotate t (ofLp x)).1, (gaussianPairRotate t (ofLp y)).1⟫_ℝ +
        ⟪(gaussianPairRotate t (ofLp x)).2, (gaussianPairRotate t (ofLp y)).2⟫_ℝ = _
      simp only [gaussianPairRotate, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      linear_combination (Real.sin_sq_add_cos_sq t) *
        (⟪(ofLp x).1,(ofLp y).1⟫_ℝ + ⟪(ofLp x).2,(ofLp y).2⟫_ℝ))

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private theorem map_toLp_prod_stdGaussian :
    ((stdGaussian E).prod (stdGaussian E)).map (toLp 2) =
      stdGaussian (WithLp 2 (E × E)) := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  simp only [← Complex.ofReal_pow, WithLp.prod_norm_sq_eq_of_L2]
  change -(‖x.fst‖^2 : ℝ) / (2:ℂ) + -(‖x.snd‖^2 : ℝ) / 2 =
    -↑(‖x.fst‖^2+‖x.snd‖^2 : ℝ) / 2
  push_cast
  ring

/-- At any angle, the position and tangent of a Gaussian rotation are
again independent standard Gaussians. -/
theorem measurePreserving_gaussianPairRotate (t : ℝ) :
    MeasurePreserving (gaussianPairRotate (E := E) t)
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  let μ := (stdGaussian E).prod (stdGaussian E)
  have hT : Measurable (toLp 2 : E × E → WithLp 2 (E × E)) :=
    (MeasurableEquiv.toLp 2 (E × E)).measurable
  have hR : Measurable (gaussianPairRotate (E := E) t) :=
    (continuous_gaussianPairRotate.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hR,?_⟩
  apply (MeasurableEquiv.toLp 2 (E × E)).map_measurableEquiv_injective
  change (μ.map (gaussianPairRotate t)).map (toLp 2) = μ.map (toLp 2)
  rw [Measure.map_map hT hR]
  have hComp : (toLp 2) ∘ gaussianPairRotate (E := E) t =
      gaussianPairRotateIsometry t ∘ (toLp 2) := rfl
  rw [hComp, ← Measure.map_map (gaussianPairRotateIsometry (E := E) t).continuous.measurable hT,
    map_toLp_prod_stdGaussian, stdGaussian_map]

/-- Integrating the exponential of a linear functional against a standard
Gaussian gives its exact moment-generating function. -/
theorem integrable_and_integral_exp_stdGaussian_inner (w : E) (c : ℝ) :
    Integrable (fun x ↦ Real.exp (c * ⟪w,x⟫_ℝ)) (stdGaussian E) ∧
      (∫ x, Real.exp (c * ⟪w,x⟫_ℝ) ∂stdGaussian E) = Real.exp (c^2 * ‖w‖^2 / 2) := by
  let L := innerSL ℝ w
  have hL : HasLaw L (gaussianReal 0 (‖w‖^2).toNNReal) (stdGaussian E) := by
    refine ⟨L.continuous.measurable.aemeasurable,?_⟩
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm]
  have hI := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖w‖^2).toNNReal) c
  refine ⟨?_,?_⟩
  · have hI' : Integrable (fun x ↦ Real.exp (c * x)) ((stdGaussian E).map L) := hL.map_eq.symm ▸ hI
    exact hI'.comp_measurable L.continuous.measurable
  · have h := mgf_gaussianReal hL c
    simpa only [mgf, L, innerSL_apply_apply, zero_mul, zero_add, Real.coe_toNNReal _ (sq_nonneg _),
      mul_comm (‖w‖^2) (c^2)] using h

end HalfSpaceKPZ
