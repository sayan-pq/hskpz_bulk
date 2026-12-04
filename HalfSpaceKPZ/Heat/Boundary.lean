module

public import HalfSpaceKPZ.Heat.RobinBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The Robin boundary derivative of the deterministic half-line kernel -/

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- Derivative of the full-line heat kernel with respect to displacement. -/
theorem hasDerivAt_heatKernel (t : ℝ≥0) (z : ℝ) :
    HasDerivAt (heatKernel t) (-(z / (t : ℝ)) * heatKernel t z) z := by
  have h₁ : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * (t : ℝ)))
      (-(2 * z) / (2 * (t : ℝ))) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq, Pi.neg_apply, Pi.pow_apply] using
      (((hasDerivAt_id z).pow 2).neg.div_const (2 * (t : ℝ)))
  have h₂ := h₁.exp.const_mul ((√(2 * Real.pi * (t : ℝ)))⁻¹)
  convert h₂ using 1
  · funext y
    exact heatKernel_apply t y
  · rw [heatKernel_apply]
    ring

/-- Translate a function and the lower endpoint of a half-line integral together. -/
theorem integral_Ioi_translate (g : ℝ → ℝ) (z : ℝ) :
    (∫ w in Ioi (0 : ℝ), g (z + w)) = ∫ u in Ioi z, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h := (measurePreserving_add_right (volume : Measure ℝ) z).integral_comp
    (MeasurableEquiv.addRight z).measurableEmbedding ((Ioi z).indicator g)
  rw [← h]
  apply integral_congr_ae
  refine ae_of_all _ fun w ↦ ?_
  have he : w + z ∈ Ioi z ↔ w ∈ Ioi (0 : ℝ) := by
    change z < w + z ↔ 0 < w
    exact ⟨fun h ↦ by linarith only [h], fun h ↦ by linarith only [h]⟩
  by_cases hw : w ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hw, indicator_of_mem (he.mpr hw), add_comm z w]
  · simp only [indicator_of_notMem hw, indicator_of_notMem (fun h ↦ hw (he.mp h))]

/-- The derivative of a continuous integrable function's upper tail integral. -/
theorem hasDerivAt_integral_Ioi {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g) (z : ℝ) :
    HasDerivAt (fun y ↦ ∫ u in Ioi y, g u) (-g z) z := by
  have hEq (y : ℝ) : (∫ u in Ioi y, g u) = (∫ u in Ioi (0 : ℝ), g u) - ∫ u in 0..y, g u := by
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := y) hi.integrableOn hi.integrableOn
    linarith only [h]
  rw [funext hEq]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_sub _

/-- The exponential correction entering the Robin image formula. -/
@[expose] noncomputable def robinCorrection (a : ℝ) (t : ℝ≥0) (z : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t (z + w)

/-- Express the Robin correction as an exponentially weighted Gaussian tail. -/
theorem robinCorrection_eq_integral_Ioi (a : ℝ) (t : ℝ≥0) (z : ℝ) :
    robinCorrection a t z = Real.exp (a * z) * ∫ u in Ioi z, Real.exp (-a * u) * heatKernel t u := by
  rw [← integral_Ioi_translate, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  dsimp only [robinCorrection]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem hasDerivAt_robinCorrection (a : ℝ) {t : ℝ≥0} (ht : t ≠ 0) (z : ℝ) :
    HasDerivAt (robinCorrection a t) (a * robinCorrection a t z - heatKernel t z) z := by
  let g (u : ℝ) := Real.exp (-a * u) * heatKernel t u
  have hg : Continuous g := (continuous_const.mul continuous_id).rexp.mul (continuous_heatKernel t)
  have hgi : Integrable g := integrable_robin_correction ht a 0 |>.congr
    (ae_of_all _ fun u ↦ by simp [g])
  have h := (((hasDerivAt_id z).const_mul a).exp).mul (hasDerivAt_integral_Ioi hg hgi z)
  convert h using 1
  · funext y
    exact robinCorrection_eq_integral_Ioi a t y
  · rw [robinCorrection_eq_integral_Ioi]
    simp only [id_eq, mul_one, g]
    have he : Real.exp (a * z) * Real.exp (-a * z) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have hcancel : Real.exp (a * z) * -(Real.exp (-a * z) * heatKernel t z) = -heatKernel t z := by
      calc
        _ = -(Real.exp (a * z) * Real.exp (-a * z) * heatKernel t z) := by ring
        _ = _ := by rw [he, one_mul]
    rw [hcancel]
    ring

/-- The Robin formula extended to real terminal positions for taking derivatives. -/
@[expose] noncomputable def robinHeatKernelAtReal (α : ℝ) (t : ℝ≥0) (x : ℝ≥0) (y : ℝ) : ℝ :=
  heatKernel t (y - x) + heatKernel t (y + x) -
    2 * (α - 1 / 2) * robinCorrection (α - 1 / 2) t (x + y)

theorem robinHeatKernelAtReal_coe (α : ℝ) (t : ℝ≥0) (x y : ℝ≥0) :
    robinHeatKernelAtReal α t x y = robinHeatKernel α t x y := rfl

theorem continuous_robinHeatKernelAtReal (α : ℝ) {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ≥0) :
    Continuous (robinHeatKernelAtReal α t x) := by
  have hR : Continuous (robinCorrection (α - 1 / 2) t) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_robinCorrection _ ht z).continuousAt
  change Continuous (fun y : ℝ ↦ heatKernel t (y - x) + heatKernel t (y + x) -
    2 * (α - 1 / 2) * robinCorrection (α - 1 / 2) t (x + y))
  exact (((continuous_heatKernel t).comp (continuous_id.sub continuous_const)).add
    ((continuous_heatKernel t).comp (continuous_id.add continuous_const))).sub
      (continuous_const.mul (hR.comp (continuous_const.add continuous_id)))

/-- The extension to negative terminal positions is given by the Robin reflection
identity. For the Neumann parameter the integral correction vanishes. -/
theorem robinHeatKernelAtReal_reflect (α : ℝ) {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ≥0) (z : ℝ) :
    robinHeatKernelAtReal α t x (-z) = robinHeatKernelAtReal α t x z -
      2 * (α - 1 / 2) * Real.exp (-(α - 1 / 2) * z) *
        ∫ y in 0..z, Real.exp ((α - 1 / 2) * y) * robinHeatKernelAtReal α t x y := by
  let a := α - 1 / 2
  let H := robinHeatKernelAtReal α t x
  let R := robinCorrection a t
  let G (y : ℝ) := Real.exp (a * y) * (R ((x : ℝ) - y) - R ((x : ℝ) + y))
  have hG (y : ℝ) : HasDerivAt G (Real.exp (a * y) * H y) y := by
    have h₁ : HasDerivAt (fun v : ℝ ↦ R ((x : ℝ) - v))
        (-(a * R ((x : ℝ) - y) - heatKernel t ((x : ℝ) - y))) y := by
      simpa only [R, Function.comp_def, id_eq, neg_one_mul, mul_neg, mul_one] using
        (hasDerivAt_robinCorrection a ht ((x : ℝ) - y)).comp y ((hasDerivAt_id y).const_sub (x : ℝ))
    have h₂ : HasDerivAt (fun v : ℝ ↦ R ((x : ℝ) + v))
        (a * R ((x : ℝ) + y) - heatKernel t ((x : ℝ) + y)) y := by
      simpa only [R, Function.comp_def, id_eq, mul_one] using
        (hasDerivAt_robinCorrection a ht ((x : ℝ) + y)).comp y ((hasDerivAt_id y).const_add (x : ℝ))
    have h := ((hasDerivAt_id y).const_mul a).exp.mul (h₁.sub h₂)
    convert h using 1
    · funext u
      rfl
    · change Real.exp (a * y) * (heatKernel t (y - x) + heatKernel t (y + x) -
        2 * a * R ((x : ℝ) + y)) = _
      simp only [id_eq, mul_one, Pi.sub_apply]
      rw [show (x : ℝ) - y = -(y - (x : ℝ)) by ring, heatKernel_neg,
        add_comm (y : ℝ) (x : ℝ)]
      ring
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hG y)
    (((continuous_const.mul continuous_id).rexp.mul
      (continuous_robinHeatKernelAtReal α ht x)).intervalIntegrable 0 z)
  have hG₀ : G 0 = 0 := by simp only [G, sub_zero, add_zero, sub_self, mul_zero]
  rw [hG₀, sub_zero] at hInt
  have hfactor : Real.exp (-a * z) * Real.exp (a * z) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hI : Real.exp (-a * z) * (∫ y in 0..z, Real.exp (a * y) * H y) =
      R ((x : ℝ) - z) - R ((x : ℝ) + z) := by
    rw [hInt]
    change Real.exp (-a * z) * (Real.exp (a * z) * _) = _
    rw [← mul_assoc, hfactor, one_mul]
  change H (-z) = H z - 2 * a * Real.exp (-a * z) * _
  rw [mul_assoc (2 * a), hI]
  change heatKernel t (-z - x) + heatKernel t (-z + x) - 2 * a * R ((x : ℝ) + -z) =
    heatKernel t (z - x) + heatKernel t (z + x) - 2 * a * R ((x : ℝ) + z) -
      2 * a * (R ((x : ℝ) - z) - R ((x : ℝ) + z))
  rw [show -z - (x : ℝ) = -(z + (x : ℝ)) by ring,
    show -z + (x : ℝ) = -(z - (x : ℝ)) by ring, heatKernel_neg, heatKernel_neg, ← sub_eq_add_neg]
  ring

/-- The inward terminal derivative at zero satisfies the manuscript's Robin condition. -/
theorem hasDerivAt_robinHeatKernelAtReal_zero (α : ℝ) {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ≥0) :
    HasDerivAt (robinHeatKernelAtReal α t x) ((α - 1 / 2) * robinHeatKernel α t x 0) 0 := by
  let a := α - 1 / 2
  have h₁ : HasDerivAt (fun y : ℝ ↦ heatKernel t (y - (x : ℝ)))
      (-((-(x : ℝ)) / (t : ℝ)) * heatKernel t (-(x : ℝ))) 0 := by
    simpa only [Function.comp_def, id_eq, zero_sub, mul_one] using
      (hasDerivAt_heatKernel t (0 - (x : ℝ))).comp 0 ((hasDerivAt_id 0).sub_const (x : ℝ))
  have h₂ : HasDerivAt (fun y : ℝ ↦ heatKernel t (y + (x : ℝ)))
      (-((x : ℝ) / (t : ℝ)) * heatKernel t (x : ℝ)) 0 := by
    simpa only [Function.comp_def, id_eq, zero_add, mul_one] using
      (hasDerivAt_heatKernel t (0 + (x : ℝ))).comp 0 ((hasDerivAt_id 0).add_const (x : ℝ))
  have h₃ : HasDerivAt (fun y : ℝ ↦ robinCorrection a t ((x : ℝ) + y))
      (a * robinCorrection a t (x : ℝ) - heatKernel t (x : ℝ)) 0 := by
    simpa only [Function.comp_def, id_eq, add_zero, mul_one] using
      (hasDerivAt_robinCorrection a ht ((x : ℝ) + 0)).comp 0 ((hasDerivAt_id 0).const_add (x : ℝ))
  convert (h₁.add h₂).sub (h₃.const_mul (2 * a)) using 1
  · funext y
    rfl
  · rw [← robinHeatKernelAtReal_coe, robinHeatKernelAtReal, NNReal.coe_zero, zero_sub, zero_add, add_zero,
      heatKernel_neg, neg_div, neg_neg]
    change a * (heatKernel t x + heatKernel t x - 2 * a * robinCorrection a t x) = _
    ring

end HalfSpaceKPZ
