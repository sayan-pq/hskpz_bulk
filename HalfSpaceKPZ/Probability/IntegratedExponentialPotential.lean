module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Convexity and directional force of an integrated exponential interaction -/

noncomputable section
public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace HalfSpaceKPZ

/-- An exponential of an affine scalar coordinate, integrated over time. -/
@[expose] def integratedExponentialPotential {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ t, exp (a t+x*b t) ∂μ

/-- The derivative is the integrated signed force in this direction. -/
@[expose] def integratedExponentialForce {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ t, b t*exp (a t+x*b t) ∂μ

theorem integratedExponentialPotential_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (x : ℝ) : 0 ≤ integratedExponentialPotential μ a b x :=
  integral_nonneg fun _ ↦ exp_nonneg _

private theorem integratedExp_le {a b x A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    exp (a+x*b) ≤ exp (A+|x| * B) := exp_le_exp.mpr <|
  add_le_add ((le_abs_self _).trans ha) ((le_abs_self (x*b)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)))

private theorem integrable_integratedExp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {a b : Ω → ℝ} (ma : Measurable a) (mb : Measurable b)
    {A B : ℝ} (ha : ∀ᵐ t ∂μ, |a t| ≤ A) (hb : ∀ᵐ t ∂μ, |b t| ≤ B) (x : ℝ) :
    Integrable (fun t ↦ exp (a t+x*b t)) μ := by
  apply Integrable.of_bound (ma.add (mb.const_mul x)).exp.aestronglyMeasurable (exp (A+|x| * B))
  filter_upwards [ha,hb] with t ht hu
  change ‖exp (a t+x*b t)‖ ≤ _
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  exact integratedExp_le ht hu

private theorem integrable_integratedExp_force {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {a b : Ω → ℝ} (ma : Measurable a) (mb : Measurable b)
    {A B : ℝ} (ha : ∀ᵐ t ∂μ, |a t| ≤ A) (hb : ∀ᵐ t ∂μ, |b t| ≤ B) (hB : 0 ≤ B) (x : ℝ) :
    Integrable (fun t ↦ b t*exp (a t+x*b t)) μ := by
  apply Integrable.of_bound (mb.mul (ma.add (mb.const_mul x)).exp).aestronglyMeasurable
    (B*exp (A+|x| * B))
  filter_upwards [ha,hb] with t ht hu
  change ‖b t*exp (a t+x*b t)‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs (b t),Real.norm_of_nonneg (exp_nonneg _)]
  exact mul_le_mul hu (integratedExp_le ht hu) (exp_nonneg _) hB

/-- Differentiating the coordinate under the time integral is justified by
local uniform domination on every fixed compact coordinate window. -/
theorem hasDerivAt_integratedExponentialPotential {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {a b : Ω → ℝ} (ma : Measurable a) (mb : Measurable b)
    {A B : ℝ} (ha : ∀ᵐ t ∂μ, |a t| ≤ A) (hb : ∀ᵐ t ∂μ, |b t| ≤ B) (hB : 0 ≤ B) (x : ℝ) :
    HasDerivAt (integratedExponentialPotential μ a b) (integratedExponentialForce μ a b x) x := by
  let U := Ioo (x-1) (x+1)
  let F (y : ℝ) (t : Ω) := exp (a t+y*b t)
  let D (y : ℝ) (t : Ω) := b t*F y t
  let C := B*exp (A+(|x|+1)*B)
  have hU : U ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hF (y : ℝ) : Integrable (F y) μ := integrable_integratedExp μ ma mb ha hb y
  have mD : AEStronglyMeasurable (D x) μ := (mb.mul (ma.add (mb.const_mul x)).exp).aestronglyMeasurable
  have hDom : ∀ᵐ t ∂μ, ∀ y ∈ U, ‖D y t‖ ≤ C := by
    filter_upwards [ha,hb] with t hat hbt
    intro y hy
    have hY : |y| ≤ |x|+1 := by
      have hDist : |y-x| ≤ 1 := abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
      calc
        _ = |(y-x)+x| := by rw [sub_add_cancel]
        _ ≤ |y-x|+|x| := abs_add_le _ _
        _ ≤ _ := by linarith only [hDist]
    unfold D F C
    rw [norm_mul,Real.norm_eq_abs (b t),Real.norm_of_nonneg (exp_nonneg _)]
    exact mul_le_mul hbt ((integratedExp_le hat hbt).trans <| exp_le_exp.mpr <|
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hY hB)) (exp_nonneg _) hB
  have hD (t : Ω) (y : ℝ) : HasDerivAt (fun y ↦ F y t) (D y t) y := by
    simpa only [F,D,id_eq,one_mul,mul_one,mul_comm] using (((hasDerivAt_id y).mul_const (b t)).const_add (a t)).exp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hU
    (Eventually.of_forall fun y ↦ (hF y).aestronglyMeasurable) (hF x) mD hDom
    (integrable_const C) (ae_of_all _ fun t y _ ↦ hD t y)).2

/-- The exponential-affine interaction is convex in the scalar coordinate. -/
theorem convexOn_integratedExponentialPotential {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {a b : Ω → ℝ} (ma : Measurable a) (mb : Measurable b)
    {A B : ℝ} (ha : ∀ᵐ t ∂μ, |a t| ≤ A) (hb : ∀ᵐ t ∂μ, |b t| ≤ B) :
    ConvexOn ℝ univ (integratedExponentialPotential μ a b) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ r s hr hs hrs
  let F (z : ℝ) (t : Ω) := exp (a t+z*b t)
  have iF (z : ℝ) : Integrable (F z) μ := integrable_integratedExp μ ma mb ha hb z
  change (∫ t, F (r*x+s*y) t ∂μ) ≤ r*(∫ t, F x t ∂μ)+s*(∫ t, F y t ∂μ)
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((iF x).const_mul r) ((iF y).const_mul s)]
  refine integral_mono (iF _) (((iF x).const_mul r).add ((iF y).const_mul s)) (fun t ↦ ?_)
  have h : a t+(r*x+s*y)*b t = r*(a t+x*b t)+s*(a t+y*b t) := by
    calc
      _ = (r+s)*(a t)+(r*x+s*y)*b t := by rw [hrs,one_mul]
      _ = _ := by ring
  unfold F
  rw [h]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) hr hs hrs

/-- The absolute force cannot exceed the potential times the sup norm of
the direction coefficients. -/
theorem abs_integratedExponentialForce_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {a b : Ω → ℝ} (ma : Measurable a) (mb : Measurable b)
    {A B : ℝ} (ha : ∀ᵐ t ∂μ, |a t| ≤ A) (hb : ∀ᵐ t ∂μ, |b t| ≤ B) (hB : 0 ≤ B) (x : ℝ) :
    |integratedExponentialForce μ a b x| ≤ B*integratedExponentialPotential μ a b x := by
  unfold integratedExponentialForce integratedExponentialPotential
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrable_integratedExp_force μ ma mb ha hb hB x).norm
    ((integrable_integratedExp μ ma mb ha hb x).const_mul B) ?_)
  filter_upwards [hb] with t ht
  rw [norm_mul,Real.norm_eq_abs (b t),Real.norm_of_nonneg (exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right ht (exp_nonneg _)

end HalfSpaceKPZ
