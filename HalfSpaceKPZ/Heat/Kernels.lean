module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Heat kernels for diffusion coefficient one half

The time argument is a positive variance in the kernel estimates. The formulas below use
the manuscript's Robin coefficient `α - 1 / 2` and Lebesgue measure on the positive half-line.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

/-- The full-space heat kernel, expressed as a function of displacement. -/
@[expose] noncomputable def heatKernel (t : ℝ≥0) (z : ℝ) : ℝ :=
  gaussianPDFReal 0 t z

theorem heatKernel_apply (t : ℝ≥0) (z : ℝ) :
    heatKernel t z = (√(2 * Real.pi * (t : ℝ)))⁻¹ * Real.exp (-z ^ 2 / (2 * (t : ℝ))) := by
  simp only [heatKernel, gaussianPDFReal, sub_zero]

/-- A positive lower bound on time gives a uniform bound on the Gaussian kernel. -/
theorem heatKernel_le_inv_sqrt_of_time_ge {v : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hv : ε ≤ (v:ℝ)) (x : ℝ) :
    heatKernel v x ≤ (√(2*Real.pi*ε))⁻¹ := by
  have hpos : 0 < 2*Real.pi*ε := by positivity
  rw [heatKernel_apply]
  have he : Real.exp (-x^2 / (2*(v:ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (mul_le_of_le_one_right (by positivity) he).trans
    (inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (by positivity))))

theorem measurable_heatKernel : Measurable (fun z : ℝ≥0 × ℝ ↦ heatKernel z.1 z.2) := by
  simp only [heatKernel_apply]
  fun_prop

@[fun_prop]
theorem continuous_heatKernel (t : ℝ≥0) : Continuous (heatKernel t) := by
  change Continuous (fun z ↦ heatKernel t z)
  simp only [heatKernel_apply]
  fun_prop

theorem heatKernel_pos {t : ℝ≥0} (ht : t ≠ 0) (z : ℝ) : 0 < heatKernel t z :=
  gaussianPDFReal_pos 0 t z ht

theorem heatKernel_nonneg (t : ℝ≥0) (z : ℝ) : 0 ≤ heatKernel t z :=
  gaussianPDFReal_nonneg 0 t z

@[simp]
theorem heatKernel_neg (t : ℝ≥0) (z : ℝ) : heatKernel t (-z) = heatKernel t z := by
  simp only [heatKernel_apply, neg_sq]

theorem integrable_heatKernel (t : ℝ≥0) : Integrable (heatKernel t) :=
  integrable_gaussianPDFReal 0 t

theorem integral_heatKernel {t : ℝ≥0} (ht : t ≠ 0) : (∫ z, heatKernel t z) = 1 :=
  integral_gaussianPDFReal_eq_one 0 ht

theorem heatKernel_le_at_zero (t : ℝ≥0) (z : ℝ) : heatKernel t z ≤ heatKernel t 0 := by
  rw [heatKernel_apply, heatKernel_apply, zero_pow (by decide), neg_zero, zero_div,
    Real.exp_zero, mul_one]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z))
    (by positivity))

/-- The killed kernel on the half-line, given by the difference of the two images. -/
@[expose] noncomputable def dirichletHeatKernel (t : ℝ≥0) (x y : ℝ≥0) : ℝ :=
  heatKernel t ((y : ℝ) - x) - heatKernel t ((y : ℝ) + x)

/-- The reflected kernel on the half-line, with unit mass at the starting point. -/
@[expose] noncomputable def neumannHeatKernel (t : ℝ≥0) (x y : ℝ≥0) : ℝ :=
  heatKernel t ((y : ℝ) - x) + heatKernel t ((y : ℝ) + x)

/-- The Robin kernel formula from Section 2 of the manuscript. -/
@[expose] noncomputable def robinHeatKernel (α : ℝ) (t : ℝ≥0) (x y : ℝ≥0) : ℝ :=
  neumannHeatKernel t x y -
    2 * (α - 1 / 2) *
      (∫ w in Ioi (0 : ℝ), Real.exp (-(α - 1 / 2) * w) * heatKernel t ((x : ℝ) + y + w))

@[simp]
theorem robinHeatKernel_half (t : ℝ≥0) (x y : ℝ≥0) :
    robinHeatKernel (1 / 2) t x y = neumannHeatKernel t x y := by
  simp only [robinHeatKernel, sub_self, mul_zero, zero_mul, sub_zero]

@[simp]
theorem dirichletHeatKernel_zero_left (t : ℝ≥0) (y : ℝ≥0) :
    dirichletHeatKernel t 0 y = 0 := by
  simp only [dirichletHeatKernel, NNReal.coe_zero, sub_zero, add_zero, sub_self]

@[simp]
theorem dirichletHeatKernel_zero_right (t : ℝ≥0) (x : ℝ≥0) :
    dirichletHeatKernel t x 0 = 0 := by
  simp only [dirichletHeatKernel, NNReal.coe_zero, zero_sub, zero_add, heatKernel_neg, sub_self]

theorem dirichletHeatKernel_le_full (t : ℝ≥0) (x y : ℝ≥0) :
    dirichletHeatKernel t x y ≤ heatKernel t ((y : ℝ) - x) :=
  sub_le_self _ (heatKernel_nonneg _ _)

theorem neumannHeatKernel_le_two_mul_full (t : ℝ≥0) (x y : ℝ≥0) :
    neumannHeatKernel t x y ≤ 2 * heatKernel t ((y : ℝ) - x) := by
  have hs : ((y : ℝ) - x) ^ 2 ≤ ((y : ℝ) + x) ^ 2 := by
    have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
    have hy : 0 ≤ (y : ℝ) := y.coe_nonneg
    nlinarith only [mul_nonneg hx hy]
  have h : heatKernel t ((y : ℝ) + x) ≤ heatKernel t ((y : ℝ) - x) := by
    simp only [heatKernel_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity)))
      (by positivity)
  rw [neumannHeatKernel, two_mul]
  exact add_le_add_right h _

theorem dirichletHeatKernel_pos {t : ℝ≥0} (ht : t ≠ 0) {x y : ℝ≥0}
    (hx : 0 < x) (hy : 0 < y) :
    0 < dirichletHeatKernel t x y := by
  have hs : ((y : ℝ) - x) ^ 2 < ((y : ℝ) + x) ^ 2 := by
    have hx' : 0 < (x : ℝ) := hx
    have hy' : 0 < (y : ℝ) := hy
    nlinarith only [mul_pos hx' hy']
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht : 0 < t)
  simp only [dirichletHeatKernel, sub_pos, heatKernel_apply]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hs) (by positivity)))
    (by positivity)

theorem dirichletHeatKernel_nonneg (t : ℝ≥0) (x y : ℝ≥0) :
    0 ≤ dirichletHeatKernel t x y := by
  by_cases ht : t = 0
  · simp only [ht, dirichletHeatKernel, heatKernel, gaussianPDFReal_zero_var, Pi.zero_apply,
      sub_self, le_refl]
  by_cases hx : x = 0
  · simp only [hx, dirichletHeatKernel_zero_left, le_refl]
  by_cases hy : y = 0
  · simp only [hy, dirichletHeatKernel_zero_right, le_refl]
  exact (dirichletHeatKernel_pos ht (pos_iff_ne_zero.mpr hx) (pos_iff_ne_zero.mpr hy)).le

private theorem heatKernel_mul_eq {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) (z u : ℝ) :
    heatKernel s u * heatKernel t (z - u) =
      heatKernel (s + t) z * gaussianPDFReal ((s : ℝ) * z / ((s : ℝ) + t)) (s * t / (s + t)) u := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs : 0 < s)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht : 0 < t)
  have hst : 0 < (s : ℝ) + t := add_pos hs' ht'
  have hroot : √(2 * Real.pi * (s : ℝ)) * √(2 * Real.pi * (t : ℝ)) =
      √(2 * Real.pi * ((s : ℝ) + t)) * √(2 * Real.pi * ((s : ℝ) * t / (s + t))) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * (s : ℝ)),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * ((s : ℝ) + t))]
    congr 1
    field_simp
  have hquad : -u ^ 2 / (2 * (s : ℝ)) + -(z - u) ^ 2 / (2 * (t : ℝ)) =
      -z ^ 2 / (2 * ((s : ℝ) + t)) +
        -(u - (s : ℝ) * z / (s + t)) ^ 2 / (2 * ((s : ℝ) * t / (s + t))) := by
    field_simp
    ring
  simp only [heatKernel_apply, gaussianPDFReal, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div]
  calc
    _ = (√(2 * Real.pi * (s : ℝ)) * √(2 * Real.pi * (t : ℝ)))⁻¹ *
        Real.exp (-u ^ 2 / (2 * (s : ℝ)) + -(z - u) ^ 2 / (2 * (t : ℝ))) := by
      rw [Real.exp_add, mul_inv]
      ring
    _ = _ := by
      rw [hroot, hquad, Real.exp_add, mul_inv]
      ring

theorem integrable_heatKernel_mul {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) (z : ℝ) :
    Integrable (fun u ↦ heatKernel s u * heatKernel t (z - u)) := by
  simp_rw [heatKernel_mul_eq hs ht]
  exact (integrable_gaussianPDFReal _ _).const_mul _

/-- The Gaussian semigroup in displacement coordinates. -/
theorem integral_heatKernel_mul {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) (z : ℝ) :
    (∫ u, heatKernel s u * heatKernel t (z - u)) = heatKernel (s + t) z := by
  have hvariance : s * t / (s + t) ≠ 0 := by positivity
  simp_rw [heatKernel_mul_eq hs ht]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hvariance, mul_one]

theorem integrable_heatKernel_between {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (x y : ℝ) : Integrable (fun z ↦ heatKernel s (z - x) * heatKernel t (y - z)) := by
  simpa only [Function.comp_def, ← sub_eq_add_neg, sub_sub_sub_cancel_right] using
    (measurePreserving_add_right (volume : Measure ℝ) (-x)).integrable_comp_emb
      (MeasurableEquiv.addRight (-x)).measurableEmbedding
      |>.mpr (integrable_heatKernel_mul hs ht (y - x))

/-- Chapman–Kolmogorov for the full-space kernel. -/
theorem integral_heatKernel_between {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    (∫ z, heatKernel s (z - x) * heatKernel t (y - z)) = heatKernel (s + t) (y - x) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-x)).integral_comp
    (MeasurableEquiv.addRight (-x)).measurableEmbedding
    (fun u ↦ heatKernel s u * heatKernel t (y - x - u))
  simpa only [← sub_eq_add_neg, sub_sub_sub_cancel_right] using
    h.trans (integral_heatKernel_mul hs ht (y - x))

/-- The parabolic factor produced by a constant-velocity spatial shear. -/
theorem heatKernel_add_drift {t : ℝ≥0} (ht : t ≠ 0) (z v : ℝ) :
    heatKernel t (z + v * t) =
      Real.exp (-v * z - v ^ 2 * t / 2) * heatKernel t z := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hquad : -(z + v * (t : ℝ)) ^ 2 / (2 * (t : ℝ)) =
      -z ^ 2 / (2 * (t : ℝ)) + (-v * z - v ^ 2 * (t : ℝ) / 2) := by
    field_simp
    ring
  rw [heatKernel_apply, heatKernel_apply, hquad, Real.exp_add]
  ring

/-- Completing the square in the local-time correction of the Robin heat kernel. -/
theorem heatKernel_mul_exp_tilt {t : ℝ≥0} (ht : t ≠ 0) (a x w : ℝ) :
    Real.exp (-a * w) * heatKernel t (x + w) =
      Real.exp (a * x + a ^ 2 * t / 2) * heatKernel t (x + w + a * t) := by
  rw [heatKernel_add_drift ht, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integrable_robin_correction {t : ℝ≥0} (ht : t ≠ 0) (a x : ℝ) :
    Integrable (fun w : ℝ ↦ Real.exp (-a * w) * heatKernel t (x + w)) := by
  let d := x + a * (t : ℝ)
  have h := ((measurePreserving_add_right (volume : Measure ℝ) d).integrable_comp_emb
    (MeasurableEquiv.addRight d).measurableEmbedding).mpr (integrable_heatKernel t)
  convert h.const_mul (Real.exp (a * x + a ^ 2 * t / 2)) using 1
  funext w
  rw [heatKernel_mul_exp_tilt ht]
  congr 2
  dsimp only [d, Function.comp_apply]
  ring

end HalfSpaceKPZ
