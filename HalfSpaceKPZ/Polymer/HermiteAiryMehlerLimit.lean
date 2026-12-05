module

public import HalfSpaceKPZ.Polymer.HermiteAiryApproximation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The shifted Mehler transition at the Hermite upper edge -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem symmetricMehlerKernel_eq {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    symmetricMehlerKernel h x y =
      let r := exp (-h)
      (√(2*Real.pi*(1-r^2)))⁻¹ *
        exp (-r*(y-x)^2/(2*(1-r^2)) - ((1-r)/(1+r))*(x^2+y^2)/4) := by
  let r := exp (-h)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hv : 0 < 1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by positivity)]
  have hnorm : √(heatKernel 1 x / heatKernel 1 y) = exp ((y^2-x^2)/4) := by
    simp only [heatKernel_apply, NNReal.coe_one, mul_one]
    rw [mul_div_mul_left _ _ (by positivity : (√(2*Real.pi))⁻¹ ≠ 0), ← exp_sub,
      sqrt_eq_rpow, ← exp_mul]
    congr 1
    ring
  change √(heatKernel 1 x / heatKernel 1 y) * ornsteinUhlenbeckKernel r x y = _
  rw [hnorm, ornsteinUhlenbeckKernel, heatKernel_apply, Real.coe_toNNReal _ hv.le]
  change _ = (√(2*Real.pi*(1-r^2)))⁻¹ *
      exp (-r*(y-x)^2/(2*(1-r^2)) - ((1-r)/(1+r))*(x^2+y^2)/4)
  rw [mul_left_comm, ← exp_add]
  congr 2
  have hrAdd : 0 < 1+r := by positivity
  field_simp
  ring

private def expThirdRemainder (d z : ℝ) : ℝ :=
  (exp (-d*z) - (1-d*z+d^2*z^2/2-d^3*z^3/6))/z^3

private theorem tendsto_expThirdRemainder {d : ℝ} (hd : 0 < d) :
    Tendsto (expThirdRemainder d) (𝓝 0) (𝓝 0) := by
  have hz : Tendsto (fun z : ℝ ↦ -d*z) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ ↦ -d*z) := by fun_prop
    simpa only [mul_zero] using hc.tendsto 0
  have h := (((Real.exp_sub_sum_range_succ_isLittleO_pow 3).tendsto_div_nhds_zero).comp hz).const_mul ((-d)^3)
  rw [mul_zero] at h
  convert h using 1
  funext z
  simp only [expThirdRemainder, Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one,
    zero_add, one_mul]
  by_cases hz' : z = 0
  · simp [hz']
  · field_simp
    ring

private theorem exp_neg_mul_eq_third (d z : ℝ) :
    exp (-d*z) = 1-d*z+d^2*z^2/2-d^3*z^3/6 + z^3*expThirdRemainder d z := by
  by_cases hz : z = 0
  · simp [hz]
  · unfold expThirdRemainder
    field_simp
    ring

private theorem tendsto_one_sub_exp_neg_mul_div {d : ℝ} (hd : 0 < d) :
    Tendsto (fun z : ℝ ↦ (1-exp (-d*z))/z) (𝓝[>] 0) (𝓝 d) := by
  have h0 : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hR : Tendsto (expThirdRemainder d) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_expThirdRemainder hd).mono_left nhdsWithin_le_nhds
  have h := (((tendsto_const_nhds (x := d)).sub (h0.const_mul (d^2/2))).add
    ((h0.pow 2).const_mul (d^3/6))).sub ((h0.pow 2).mul hR)
  simp only [show (0:ℝ)^2 = 0 by norm_num, mul_zero, sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [exp_neg_mul_eq_third]
  field_simp
  ring

private theorem tendsto_mehler_cubic {d : ℝ} (hd : 0 < d) :
    Tendsto (fun z : ℝ ↦ (d*z*(1+exp (-d*z))-2*(1-exp (-d*z)))/z^3)
      (𝓝[>] 0) (𝓝 (d^3/6)) := by
  have h0 : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hR : Tendsto (expThirdRemainder d) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_expThirdRemainder hd).mono_left nhdsWithin_le_nhds
  have h := (((tendsto_const_nhds (x := d^3/6)).sub (h0.const_mul (d^4/6))).add
    (hR.const_mul 2)).add (((h0.const_mul d).mul hR))
  simp only [mul_zero, sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [exp_neg_mul_eq_third]
  field_simp
  ring

private def scaledMehlerFormula (d x y z : ℝ) : ℝ :=
  let r := exp (-d*z)
  let v := (1-r^2)/z
  (√(2*Real.pi*v))⁻¹ *
    exp (((d*z*(1+r)-2*(1-r))/z^3)/(1+r) -
      ((1-r)/z)/(1+r)*(x+y) - z*((1-r)/(1+r))*(x^2+y^2)/4 -
      r*(y-x)^2/(2*v))

private theorem tendsto_scaledMehlerFormula {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    Tendsto (scaledMehlerFormula d x y) (𝓝[>] 0)
      (𝓝 ((√(4*Real.pi*d))⁻¹ * exp (d^3/12-d*(x+y)/2-(y-x)^2/(4*d)))) := by
  let r (z : ℝ) := exp (-d*z)
  let v (z : ℝ) := (1-r z^2)/z
  have hz : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto r (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous r := by unfold r; fun_prop
    simpa only [r, mul_zero, exp_zero] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hA : Tendsto (fun z ↦ 1+r z) (𝓝[>] 0) (𝓝 2) := by
    convert (tendsto_const_nhds (x := (1:ℝ))).add hr using 1
    norm_num
  have hu : Tendsto (fun z ↦ (1-r z)/z) (𝓝[>] 0) (𝓝 d) :=
    tendsto_one_sub_exp_neg_mul_div hd
  have hv : Tendsto v (𝓝[>] 0) (𝓝 (2*d)) := by
    rw [mul_comm 2]
    apply (hu.mul hA).congr'
    exact Eventually.of_forall fun z ↦ by unfold v; ring
  have hC := (tendsto_mehler_cubic hd).div hA (by norm_num)
  have hX := (hu.div hA (by norm_num)).mul_const (x+y)
  have hQ := (((hz.mul (((tendsto_const_nhds (x := (1:ℝ))).sub hr).div hA (by norm_num))).mul_const
    (x^2+y^2)).div_const 4)
  have hD := (hr.mul_const ((y-x)^2)).div (hv.const_mul 2) (by positivity)
  have hE := ((hC.sub hX).sub hQ).sub hD
  have hP := (continuous_sqrt.continuousAt.tendsto.comp (hv.const_mul (2*Real.pi))).inv₀
    (by positivity : √(2*Real.pi*(2*d)) ≠ 0)
  have h := hP.mul (continuous_exp.continuousAt.tendsto.comp hE)
  convert h using 1
  · rfl
  · have hp : 2*Real.pi*(2*d) = 4*Real.pi*d := by ring
    have he : d^3/6/2-(d/2)*(x+y)-(0*((1-1)/2)*(x^2+y^2)/4)-
        1*(y-x)^2/(2*(2*d)) = d^3/12-d*(x+y)/2-(y-x)^2/(4*d) := by ring
    simp only [hp, he]

private theorem hermiteSoftEdgeMesh_pos (n : ℕ) : 0 < hermiteSoftEdgeSpatialMesh (n+1) := by
  unfold hermiteSoftEdgeSpatialMesh
  positivity

private theorem hermiteSoftEdgeTimeMesh_pos (n : ℕ) : 0 < hermiteSoftEdgeTimeMesh (n+1) := by
  unfold hermiteSoftEdgeTimeMesh
  positivity

private theorem tendsto_hermiteSoftEdgeTimeMesh : Tendsto (fun n : ℕ ↦ hermiteSoftEdgeTimeMesh (n+1))
    atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hN : Tendsto (fun n : ℕ ↦ ((n+1 : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_atTop_add_const_right _ (1:ℝ)
        tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp hN
  · exact Eventually.of_forall hermiteSoftEdgeTimeMesh_pos

private theorem hermiteSoftEdgeMesh_sq (n : ℕ) :
    hermiteSoftEdgeSpatialMesh (n+1)^2 = hermiteSoftEdgeTimeMesh (n+1) := by
  unfold hermiteSoftEdgeSpatialMesh hermiteSoftEdgeTimeMesh
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ ((n+1:ℕ):ℝ))]
  norm_num

private theorem hermiteSoftEdgeTimeMesh_cube (n : ℕ) :
    ((n+1:ℕ):ℝ) * hermiteSoftEdgeTimeMesh (n+1)^3 = 1 := by
  have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  unfold hermiteSoftEdgeTimeMesh
  rw [← Real.rpow_mul_natCast hn.le]
  norm_num
  rw [Real.rpow_neg_one]
  exact mul_inv_cancel₀ (by positivity)

private theorem sqrt_mul_hermiteSoftEdgeMeshes (n : ℕ) :
    √((n+1:ℕ):ℝ) * hermiteSoftEdgeSpatialMesh (n+1) * hermiteSoftEdgeTimeMesh (n+1) = 1 := by
  have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  unfold hermiteSoftEdgeSpatialMesh hermiteSoftEdgeTimeMesh
  rw [sqrt_eq_rpow, ← Real.rpow_add hn, ← Real.rpow_add hn]
  norm_num

private theorem scaled_symmetricMehlerKernel_eq {d : ℝ} (hd : 0 < d) (n : ℕ) (x y : ℝ) :
    hermiteSoftEdgeSpatialMesh (n+1) * exp (((n+1:ℕ):ℝ)*(hermiteSoftEdgeTimeMesh (n+1)*d)) *
      symmetricMehlerKernel (hermiteSoftEdgeTimeMesh (n+1)*d)
        (hermiteSoftEdgePosition (n+1) x) (hermiteSoftEdgePosition (n+1) y) =
      scaledMehlerFormula d x y (hermiteSoftEdgeTimeMesh (n+1)) := by
  let N : ℝ := ((n+1:ℕ):ℝ)
  let z := hermiteSoftEdgeTimeMesh (n+1)
  let m := hermiteSoftEdgeSpatialMesh (n+1)
  let r := exp (-d*z)
  let X := hermiteSoftEdgePosition (n+1) x
  let Y := hermiteSoftEdgePosition (n+1) y
  have hz : 0 < z := hermiteSoftEdgeTimeMesh_pos n
  have hm : 0 < m := hermiteSoftEdgeMesh_pos n
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (by linarith only [mul_pos hd hz])
  have hrAdd : 0 < 1+r := by positivity
  have hv : 0 < 1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr') hrAdd]
  have hm2 : m^2 = z := hermiteSoftEdgeMesh_sq n
  have hN : N = 1/z^3 := (eq_div_iff (pow_ne_zero _ hz.ne')).mpr (hermiteSoftEdgeTimeMesh_cube n)
  have hNm : √N*m = 1/z := (eq_div_iff hz.ne').mpr (sqrt_mul_hermiteSoftEdgeMeshes n)
  have hXX : X^2+Y^2 = 8*N + 4*(x+y)/z + z*(x^2+y^2) := by
    calc
      _ = 8*(√N)^2 + 4*(√N*m)*(x+y) + m^2*(x^2+y^2) := by
        change (2*√N+m*x)^2+(2*√N+m*y)^2 = _
        ring
      _ = _ := by rw [sq_sqrt (by positivity : 0 ≤ N), hNm, hm2]; ring
  have hYX : (Y-X)^2 = z*(y-x)^2 := by
    change ((2*√N+m*y)-(2*√N+m*x))^2 = _
    rw [show (2*√N+m*y)-(2*√N+m*x) = m*(y-x) by ring, mul_pow, hm2]
  have hS : √z = m := by rw [← hm2, sqrt_sq hm.le]
  have he : N*(z*d) + (-r*(Y-X)^2/(2*(1-r^2)) - ((1-r)/(1+r))*(X^2+Y^2)/4) =
      ((d*z*(1+r)-2*(1-r))/z^3)/(1+r) -
        ((1-r)/z)/(1+r)*(x+y) - z*((1-r)/(1+r))*(x^2+y^2)/4 -
        r*(y-x)^2/(2*((1-r^2)/z)) := by
    rw [hXX, hYX, hN]
    field_simp
    ring
  change m*exp (N*(z*d))*symmetricMehlerKernel (z*d) X Y = scaledMehlerFormula d x y z
  rw [symmetricMehlerKernel_eq (mul_pos hz hd)]
  simp only [show -(z*d) = -d*z by ring]
  change m*exp (N*(z*d))*((√(2*Real.pi*(1-r^2)))⁻¹ *
    exp (-r*(Y-X)^2/(2*(1-r^2)) - ((1-r)/(1+r))*(X^2+Y^2)/4)) = _
  calc
    _ = (m/√(2*Real.pi*(1-r^2))) *
        exp (N*(z*d) + (-r*(Y-X)^2/(2*(1-r^2)) - ((1-r)/(1+r))*(X^2+Y^2)/4)) := by
      rw [exp_add]
      ring
    _ = _ := by
      unfold scaledMehlerFormula
      change _ = (√(2*Real.pi*((1-r^2)/z)))⁻¹ * _
      rw [← mul_div_assoc, sqrt_div (by positivity : 0 ≤ 2*Real.pi*(1-r^2)), hS, inv_div, he]

/-- The conjugated shifted Mehler transition has exactly the Airy heat
kernel limit in the upper-edge space and time scales. -/
theorem tendsto_scaled_symmetricMehlerKernel {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    Tendsto (fun n : ℕ ↦ hermiteSoftEdgeSpatialMesh (n+1) *
      exp (((n+1:ℕ):ℝ)*(hermiteSoftEdgeTimeMesh (n+1)*d)) *
      symmetricMehlerKernel (hermiteSoftEdgeTimeMesh (n+1)*d)
        (hermiteSoftEdgePosition (n+1) x) (hermiteSoftEdgePosition (n+1) y)) atTop
      (𝓝 ((√(4*Real.pi*d))⁻¹ * exp (d^3/12-d*(x+y)/2-(y-x)^2/(4*d)))) := by
  exact ((tendsto_scaledMehlerFormula hd x y).comp tendsto_hermiteSoftEdgeTimeMesh).congr'
    (Eventually.of_forall fun n ↦ (scaled_symmetricMehlerKernel_eq hd n x y).symm)

/-- The scaled Mehler contribution is bounded by a decaying exponential
in its first spatial coordinate, uniformly on two prescribed upper rays. -/
theorem exists_scaled_symmetricMehlerKernel_rowBound {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ x ≥ a, ∀ y ≥ b,
      ‖hermiteSoftEdgeSpatialMesh (n+1) *
        exp (((n+1:ℕ):ℝ)*(hermiteSoftEdgeTimeMesh (n+1)*d)) *
        symmetricMehlerKernel (hermiteSoftEdgeTimeMesh (n+1)*d)
          (hermiteSoftEdgePosition (n+1) x) (hermiteSoftEdgePosition (n+1) y)‖ ≤
        C * exp (-(d/4)*(x-a)) := by
  let A := d^3/12 + 1
  let C := (√(2*Real.pi*d))⁻¹ * exp (A + d*|a+b|)
  refine ⟨C,by unfold C; positivity,?_⟩
  let r (z : ℝ) := exp (-d*z)
  let v (z : ℝ) := (1-r z^2)/z
  let L (z : ℝ) := ((1-r z)/z)/(1+r z)
  let U (z : ℝ) := ((d*z*(1+r z)-2*(1-r z))/z^3)/(1+r z)
  have hA : Tendsto (fun z ↦ 1+r z) (𝓝[>] 0) (𝓝 2) := by
    have hc : Continuous (fun z ↦ 1+r z) := by unfold r; fun_prop
    simpa [r, one_add_one_eq_two] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hv : Tendsto v (𝓝[>] 0) (𝓝 (2*d)) := by
    rw [mul_comm 2]
    apply ((tendsto_one_sub_exp_neg_mul_div hd).mul hA).congr'
    exact Eventually.of_forall fun z ↦ by unfold v r; ring
  have hL : Tendsto L (𝓝[>] 0) (𝓝 (d/2)) :=
    (tendsto_one_sub_exp_neg_mul_div hd).div hA (by norm_num)
  have hU : Tendsto U (𝓝[>] 0) (𝓝 (d^3/12)) := by
    convert (tendsto_mehler_cubic hd).div hA (by norm_num) using 1
    congr 1
    ring
  filter_upwards [(hv.comp tendsto_hermiteSoftEdgeTimeMesh).eventually_const_lt (show d < 2*d by linarith),
    (hL.comp tendsto_hermiteSoftEdgeTimeMesh).eventually_const_lt (show d/4 < d/2 by linarith),
    (hL.comp tendsto_hermiteSoftEdgeTimeMesh).eventually_lt_const (show d/2 < d by linarith),
    (hU.comp tendsto_hermiteSoftEdgeTimeMesh).eventually_lt_const (show d^3/12 < A by unfold A; linarith)]
    with n hvn hLl hLu hUn x hx y hy
  let z := hermiteSoftEdgeTimeMesh (n+1)
  change d < v z at hvn
  change d/4 < L z at hLl
  change L z < d at hLu
  change U z < A at hUn
  have hz : 0 < z := hermiteSoftEdgeTimeMesh_pos n
  have hr : 0 < r z := exp_pos _
  have hr' : r z < 1 := exp_lt_one_iff.mpr (by linarith only [mul_pos hd hz])
  have hvz : 0 < v z := hd.trans hvn
  have hLz : 0 < L z := (by positivity : 0 < d/4).trans hLl
  have hLin : -L z*(x+y) ≤ d*|a+b| - (d/4)*(x-a) := by
    have hx' := mul_le_mul_of_nonneg_right hLl.le (sub_nonneg.mpr hx)
    have hy' := mul_nonneg hLz.le (sub_nonneg.mpr hy)
    have hB : -(L z*(a+b)) ≤ d*|a+b| := by
      calc
        _ = L z*(-(a+b)) := by ring
        _ ≤ L z*|a+b| := mul_le_mul_of_nonneg_left (neg_le_abs _) hLz.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hLu.le (abs_nonneg _)
    calc
      _ = -(L z*(x-a)) - L z*(y-b) - L z*(a+b) := by ring
      _ ≤ _ := by linarith only [hx',hy',hB]
  have hQuad : 0 ≤ z*((1-r z)/(1+r z))*(x^2+y^2)/4 := by
    have hr₁ : 0 ≤ 1-r z := sub_nonneg.mpr hr'.le
    positivity
  have hDiff : 0 ≤ r z*(y-x)^2/(2*v z) := by positivity
  have hpref : (√(2*Real.pi*v z))⁻¹ ≤ (√(2*Real.pi*d))⁻¹ := by
    exact inv_anti₀ (by positivity) (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvn.le (by positivity)))
  rw [scaled_symmetricMehlerKernel_eq hd]
  change ‖(√(2*Real.pi*v z))⁻¹ * exp (U z-L z*(x+y) -
      z*((1-r z)/(1+r z))*(x^2+y^2)/4 - r z*(y-x)^2/(2*v z))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (√(2*Real.pi*d))⁻¹ * exp ((A+d*|a+b|) + (-(d/4)*(x-a))) := by
      apply mul_le_mul hpref (exp_le_exp.mpr _) (exp_pos _).le (by positivity)
      linarith only [hUn,hLin,hQuad,hDiff]
    _ = _ := by rw [exp_add, ← mul_assoc]

/-- The occupied Hermite modes in the spectral shift and upper-edge coordinates. -/
@[expose] def hermiteSoftEdgeOccupiedKernel {k : ℕ} (n : ℕ) (t : Fin k → ℝ)
    (p q : Fin k × ℝ) : ℝ :=
  hermiteSoftEdgeSpatialMesh (n+1) *
    ∑ i : Fin (n+1), exp (((i.val:ℝ)-(n+1:ℕ)) *
      (hermiteSoftEdgeTimeMesh (n+1)*t p.1-hermiteSoftEdgeTimeMesh (n+1)*t q.1)) *
      gaussianHermiteFunction i.val (hermiteSoftEdgePosition (n+1) p.2) *
      gaussianHermiteFunction i.val (hermiteSoftEdgePosition (n+1) q.2)

private def mehlerCorrection {k : ℕ} (n : ℕ) (t : Fin k → ℝ) (p q : Fin k × ℝ) : ℝ :=
  if t p.1 < t q.1 then
    let h := hermiteSoftEdgeTimeMesh (n+1)*(t q.1-t p.1)
    hermiteSoftEdgeSpatialMesh (n+1) * exp (((n+1:ℕ):ℝ)*h) *
      symmetricMehlerKernel h (hermiteSoftEdgePosition (n+1) p.2) (hermiteSoftEdgePosition (n+1) q.2)
  else 0

private theorem hermiteSoftEdgeKernel_eq_sub_mehlerCorrection {k : ℕ} (n : ℕ) (t : Fin k → ℝ)
    (p q : Fin k × ℝ) :
    hermiteSoftEdgeKernel n t p q = hermiteSoftEdgeOccupiedKernel n t p q - mehlerCorrection n t p q := by
  let h := hermiteSoftEdgeTimeMesh (n+1)
  have hpos : 0 < h := hermiteSoftEdgeTimeMesh_pos n
  have hlt : h*t p.1 < h*t q.1 ↔ t p.1 < t q.1 := mul_lt_mul_iff_right₀ hpos
  unfold hermiteSoftEdgeKernel hermiteSoftEdgeOccupiedKernel mehlerCorrection shiftedExtendedHermiteKernel
  change _ * (_ - (if h*t p.1 < h*t q.1 then _ else _)) = _
  simp only [hlt, mul_sub]
  split_ifs <;> ring

private theorem exists_mehlerCorrection_rowEnvelope {k : ℕ} (t b : Fin k → ℝ) :
    ∃ g : Fin k × ℝ → ℝ,
      Integrable g (extendedAiryGapRegion b) ∧ (∀ p, 0 ≤ g p) ∧
      (∀ᶠ n in atTop, ∀ p, b p.1 < p.2 → ∀ q, b q.1 < q.2 → ‖mehlerCorrection n t p q‖ ≤ g p) := by
  classical
  obtain ⟨L,hL⟩ := Finite.bddBelow_range b
  let μ₀ := (Measure.count : Measure (Fin k)).prod (volume : Measure ℝ)
  let μ₁ := (Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi L))
  have hμ : extendedAiryGapRegion b ≤ μ₁ := by
    have hin : {p : Fin k × ℝ | b p.1 < p.2} ⊆ (univ : Set (Fin k)) ×ˢ Ioi L :=
      fun p hp ↦ ⟨mem_univ _, (hL (mem_range_self p.1)).trans_lt hp⟩
    calc
      extendedAiryGapRegion b ≤ μ₀.restrict (univ ×ˢ Ioi L) := Measure.restrict_mono hin le_rfl
      _ = _ := by dsimp [μ₀, μ₁]; rw [← Measure.prod_restrict, Measure.restrict_univ]
  let a (i j : Fin k) := (t j-t i)/4
  have hC (ij : Fin k × Fin k) :
      ∃ C : ℝ, 0 ≤ C ∧ (∀ᶠ n : ℕ in atTop, ∀ x ≥ L, ∀ y ≥ L,
        ‖mehlerCorrection n t (ij.1,x) (ij.2,y)‖ ≤ C * exp (-(a ij.1 ij.2)*(x-L))) := by
    by_cases hh : t ij.1 < t ij.2
    · obtain ⟨C,hC,hb⟩ := exists_scaled_symmetricMehlerKernel_rowBound (sub_pos.mpr hh) L L
      refine ⟨C,hC.le,?_⟩
      filter_upwards [hb] with n hn x hx y hy
      simpa [mehlerCorrection,hh,a] using hn x hx y hy
    · exact ⟨0,le_rfl, Eventually.of_forall (by simp [mehlerCorrection,hh])⟩
  choose C hCn hCbd using hC
  let G (ij : Fin k × Fin k) (p : Fin k × ℝ) :=
    if t ij.1 < t ij.2 then C ij * exp (-(a ij.1 ij.2)*(p.2-L)) else 0
  let g (p : Fin k × ℝ) := ∑ ij : Fin k × Fin k, G ij p
  have hGn (ij : Fin k × Fin k) (p : Fin k × ℝ) : 0 ≤ G ij p := by
    unfold G
    split_ifs
    · exact mul_nonneg (hCn ij) (exp_pos _).le
    · exact le_rfl
  have hGi (ij : Fin k × Fin k) : Integrable (G ij) (extendedAiryGapRegion b) := by
    apply Integrable.mono_measure _ hμ
    by_cases hh : t ij.1 < t ij.2
    · have hpos : 0 < a ij.1 ij.2 := div_pos (sub_pos.mpr hh) (by norm_num)
      have hIp : Integrable (fun z : ℝ ↦ C ij * exp (-(a ij.1 ij.2)*(z-L)))
          (volume.restrict (Ioi L)) := by
        simp_rw [mul_sub, sub_eq_add_neg, exp_add, ← mul_assoc]
        exact ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hpos) L).const_mul _).mul_const _
      have hP := memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr hIp).comp_snd (Measure.count : Measure (Fin k)))
      simpa only [G, hh, ↓reduceIte] using hP
    · simp [G, hh]
  refine ⟨g, integrable_finsetSum _ (fun ij _ ↦ hGi ij),
    fun p ↦ Finset.sum_nonneg fun ij _ ↦ hGn ij p, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hCbd] with n hn p hp q hq
  by_cases hh : t p.1 < t q.1
  · have hpL : L ≤ p.2 := (hL (mem_range_self p.1)).trans hp.le
    have hqL : L ≤ q.2 := (hL (mem_range_self q.1)).trans hq.le
    calc
      _ ≤ G (p.1,q.1) p := by simpa only [G, hh, ↓reduceIte] using hn (p.1,q.1) p.2 hpL q.2 hqL
      _ ≤ g p := Finset.single_le_sum (fun ij _ ↦ hGn ij p) (Finset.mem_univ (p.1,q.1))
  · simp [mehlerCorrection, hh, g, Finset.sum_nonneg fun ij _ ↦ hGn ij p]

/-- The asymptotic estimates left for the occupied Hermite modes. -/
@[expose] def HermiteOccupiedSoftEdgeConvergence {k : ℕ} (t : Fin k → ℝ) : Prop :=
  (∀ p q, Tendsto (fun n ↦ hermiteSoftEdgeOccupiedKernel n t p q) atTop
    (𝓝 (∫ r in Ioi (0:ℝ), exp ((t q.1-t p.1)*r)*airyAi (p.2+r)*airyAi (q.2+r)))) ∧
  (∀ b, ∃ g : Fin k × ℝ → ℝ,
    Integrable g (extendedAiryGapRegion b) ∧ (∀ p, 0 ≤ g p) ∧
    (∀ᶠ n in atTop, ∀ p, b p.1 < p.2 → ∀ q, b q.1 < q.2 →
      ‖hermiteSoftEdgeOccupiedKernel n t p q‖ ≤ g p))

/-- The occupied-mode estimates suffice for the entire extended Hermite
kernel limit, including the increasing-time subtracted branch. -/
theorem HermiteOccupiedSoftEdgeConvergence.to_extended {k : ℕ} {t : Fin k → ℝ}
    (h : HermiteOccupiedSoftEdgeConvergence t) : HermiteSoftEdgeConvergence t := by
  constructor
  · intro p q
    simp_rw [hermiteSoftEdgeKernel_eq_sub_mehlerCorrection]
    by_cases hh : t p.1 < t q.1
    · have hM := tendsto_scaled_symmetricMehlerKernel (sub_pos.mpr hh) p.2 q.2
      rw [extendedAiryKernel_eq_positive_integral_sub_heatKernel hh]
      simp only [mehlerCorrection, hh, ↓reduceIte]
      simpa only [one_div] using (h.1 p q).sub hM
    · simpa [mehlerCorrection, hh, extendedAiryKernel, le_of_not_gt hh] using h.1 p q
  · intro b
    obtain ⟨g₁,hi₁,hn₁,hB₁⟩ := h.2 b
    obtain ⟨g₂,hi₂,hn₂,hB₂⟩ := exists_mehlerCorrection_rowEnvelope t b
    refine ⟨fun p ↦ g₁ p+g₂ p,hi₁.add hi₂,fun p ↦ add_nonneg (hn₁ p) (hn₂ p),?_⟩
    filter_upwards [hB₁,hB₂] with n h₁ h₂ p hp q hq
    rw [hermiteSoftEdgeKernel_eq_sub_mehlerCorrection]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ p hp q hq) (h₂ p hp q hq))

/-- The finite determinantal identity and the occupied-mode estimates
imply Airy rectangle positivity at arbitrary distinct times. -/
theorem extendedAiryGapFunction_rectangle_nonneg_of_occupiedHermite {k : ℕ}
    (t : Fin (k+1) → ℝ) (ht : Function.Injective t)
    (hF : ∀ s : Fin (k+1) → ℝ, ∀ hs : StrictMono s, HermiteMultitimeGapIdentity s hs)
    (hE : ∀ s : Fin (k+1) → ℝ, StrictMono s → HermiteOccupiedSoftEdgeConvergence s)
    (a b : Fin (k+1) → ℝ) (hab : a ≤ b) :
    0 ≤ gapRectangleIncrement (extendedAiryGapFunction t) a b :=
  extendedAiryGapFunction_rectangle_nonneg_of_distinct_hermite t ht hF
    (fun s hs ↦ (hE s hs).to_extended) a b hab

end HalfSpaceKPZ.Polymer
