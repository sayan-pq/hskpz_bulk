module

public import HalfSpaceKPZ.Heat.Kernels
public import HalfSpaceKPZ.Polymer.ExponentialKernelPositivity

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Scalar Ornstein–Uhlenbeck transitions -/

public section

open MeasureTheory Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- A stationary scalar Ornstein–Uhlenbeck transition with correlation parameter `r`. -/
@[expose] noncomputable def ornsteinUhlenbeckKernel (r x y : ℝ) : ℝ :=
  heatKernel (1-r^2).toNNReal (y-r*x)

/-- The scalar OU transition conjugated into Lebesgue measure. -/
@[expose] noncomputable def symmetricMehlerKernel (h x y : ℝ) : ℝ :=
  √(heatKernel 1 x / heatKernel 1 y) * ornsteinUhlenbeckKernel (exp (-h)) x y

theorem continuous_symmetricMehlerKernel (h : ℝ) :
    Continuous (Function.uncurry (symmetricMehlerKernel h)) := by
  have hNorm : Continuous (fun p : ℝ × ℝ ↦ √(heatKernel 1 p.1 / heatKernel 1 p.2)) :=
    continuous_sqrt.comp (((continuous_heatKernel 1).comp continuous_fst).div
      ((continuous_heatKernel 1).comp continuous_snd) fun p ↦ (heatKernel_pos one_ne_zero p.2).ne')
  have hK : Continuous (fun p : ℝ × ℝ ↦ ornsteinUhlenbeckKernel (exp (-h)) p.1 p.2) := by
    unfold ornsteinUhlenbeckKernel
    fun_prop
  exact hNorm.mul hK

private theorem ouVariance_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : 0 < 1-r^2 := by
  nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by positivity)]

/-- The Ornstein–Uhlenbeck transition has strictly positive minors on ordered
starting and ending configurations. -/
theorem det_ornsteinUhlenbeckKernel_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det := by
  let v : ℝ := 1-r^2
  have hv : 0 < v := ouVariance_pos hr.le hr'
  let a (i : Fin n) := r*x i
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ exp ((a i/v)*y j)
  let c (i : Fin n) := (√(2*Real.pi*v))⁻¹ * exp (-(a i)^2/(2*v))
  let d (j : Fin n) := exp (-(y j)^2/(2*v))
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ d j * A i j
  have hFact : (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)) =
      Matrix.of fun i j ↦ c i * B i j := by
    ext i j
    change heatKernel v.toNNReal (y j-a i) = c i * (d j * exp ((a i/v)*y j))
    simp only [heatKernel_apply, Real.coe_toNNReal v hv.le, c, d]
    have hExp : -(y j-a i)^2/(2*v) =
        -(a i)^2/(2*v) + (-(y j)^2/(2*v) + (a i/v)*y j) := by
      field_simp
      ring
    rw [hExp, exp_add, exp_add]
    ring
  have hmono : StrictMono fun i : Fin n ↦ a i/v := by
    intro i j h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hx h) hr) hv
  rw [hFact, Matrix.det_mul_column c B, Matrix.det_mul_row d A]
  exact mul_pos (Finset.prod_pos fun i _ ↦ mul_pos (inv_pos.mpr (sqrt_pos.mpr (by positivity))) (exp_pos _))
    (mul_pos (Finset.prod_pos fun i _ ↦ exp_pos _) (det_exp_mul_pos _ _ hmono hy))

private theorem heatKernel_scale (v : ℝ≥0) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    heatKernel v z = s * heatKernel ((s^2).toNNReal * v) (s*z) := by
  simp only [heatKernel_apply, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg s)]
  have hconst : 2*Real.pi*(s^2*(v:ℝ)) = s^2*(2*Real.pi*(v:ℝ)) := by ring
  have hExp : -(s*z)^2/(2*(s^2*(v:ℝ))) = -z^2/(2*(v:ℝ)) := by
    rw [mul_pow, ← mul_neg, show 2 * (s^2 * (v:ℝ)) = s^2 * (2*(v:ℝ)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')]
  rw [hExp, hconst, sqrt_mul (sq_nonneg s), sqrt_sq hs.le, mul_inv, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

private theorem ouVariance_mul {r s : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hs : 0 ≤ s) (hs' : s < 1) :
    (s^2).toNNReal * (1-r^2).toNNReal + (1-s^2).toNNReal = (1-(r*s)^2).toNNReal := by
  have hrs : r*s < 1 := (mul_le_of_le_one_right hr hs'.le).trans_lt hr'
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg s),
    Real.coe_toNNReal _ (ouVariance_pos hr hr').le, Real.coe_toNNReal _ (ouVariance_pos hs hs').le,
    Real.coe_toNNReal _ (ouVariance_pos (mul_nonneg hr hs) hrs).le]
  ring

/-- Scalar Chapman–Kolmogorov with multiplication of the correlation parameters. -/
theorem integral_ornsteinUhlenbeckKernel_mul {r s : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hs : 0 < s) (hs' : s < 1) (x y : ℝ) :
    (∫ z, ornsteinUhlenbeckKernel r x z * ornsteinUhlenbeckKernel s z y) =
      ornsteinUhlenbeckKernel (r*s) x y := by
  let v : ℝ≥0 := (s^2).toNNReal * (1-r^2).toNNReal
  let w : ℝ≥0 := (1-s^2).toNNReal
  let f (z : ℝ) := heatKernel v (z-s*(r*x)) * heatKernel w (y-z)
  have hv : v ≠ 0 := mul_ne_zero (by positivity) (by
    exact (Real.toNNReal_pos.mpr (ouVariance_pos hr hr')).ne')
  have hw : w ≠ 0 := (Real.toNNReal_pos.mpr (ouVariance_pos hs.le hs')).ne'
  have hEq (z : ℝ) :
      ornsteinUhlenbeckKernel r x z * ornsteinUhlenbeckKernel s z y = s * f (s*z) := by
    unfold ornsteinUhlenbeckKernel f
    rw [heatKernel_scale _ hs (z-r*x), mul_sub, mul_assoc]
  simp_rw [hEq]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  unfold f
  rw [integral_heatKernel_between hv hw, show v+w = (1-(r*s)^2).toNNReal from
    ouVariance_mul hr hr' hs.le hs']
  unfold ornsteinUhlenbeckKernel
  congr 2
  ring

/-- The conjugated Mehler propagation composes in Lebesgue measure with
addition of the positive time durations. -/
theorem integral_symmetricMehlerKernel_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : ℝ) :
    (∫ z, symmetricMehlerKernel a x z * symmetricMehlerKernel b z y) =
      symmetricMehlerKernel (a+b) x y := by
  let h := heatKernel 1
  have hp (z : ℝ) : 0 < h z := heatKernel_pos one_ne_zero _
  have hProd (z : ℝ) :
      symmetricMehlerKernel a x z * symmetricMehlerKernel b z y =
        √(h x/h y) *
          (ornsteinUhlenbeckKernel (exp (-a)) x z * ornsteinUhlenbeckKernel (exp (-b)) z y) := by
    unfold symmetricMehlerKernel
    change (√(h x/h z)*_) * (√(h z/h y)*_) = _
    have hRoot : √(h x/h z)*√(h z/h y) = √(h x/h y) := by
      rw [← sqrt_mul (div_nonneg (hp x).le (hp z).le)]
      congr 1
      field_simp [(hp z).ne',(hp y).ne']
    rw [← hRoot]
    ring
  simp_rw [hProd, integral_const_mul]
  rw [integral_ornsteinUhlenbeckKernel_mul (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)) (exp_pos _)
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)), ← exp_add, ← neg_add]
  rfl

/-- Detailed balance with the stationary standard normal density. -/
theorem ornsteinUhlenbeckKernel_detailedBalance {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (x y : ℝ) : heatKernel 1 x * ornsteinUhlenbeckKernel r x y =
      heatKernel 1 y * ornsteinUhlenbeckKernel r y x := by
  have hvar := ouVariance_pos hr hr'
  simp only [ornsteinUhlenbeckKernel, heatKernel_apply, NNReal.coe_one, mul_one,
    Real.coe_toNNReal _ hvar.le]
  rw [mul_mul_mul_comm, ← exp_add, mul_mul_mul_comm, ← exp_add]
  congr 2
  field_simp
  ring

end HalfSpaceKPZ.Polymer
