module

public import HalfSpaceKPZ.Heat.Kernels
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Positivity and normal Gaussian bounds for the Robin heat kernel -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

theorem heatKernel_lt_of_nonneg_of_lt {t : ℝ≥0} (ht : t ≠ 0) {z u : ℝ}
    (hz : 0 ≤ z) (hzu : z < u) : heatKernel t u < heatKernel t z := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hsq : z ^ 2 < u ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hzu) (show 0 < u + z by linarith)]
  simp only [heatKernel_apply]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity)))
    (by positivity)

private theorem robin_correction_lt {t : ℝ≥0} (ht : t ≠ 0) {a z : ℝ}
    (ha : 0 < a) (hz : 0 ≤ z) :
    a * (∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t (z + w)) < heatKernel t z := by
  let f (w : ℝ) := Real.exp (-a * w) * heatKernel t (z + w)
  let g (w : ℝ) := Real.exp (-a * w) * heatKernel t z
  have hf : IntegrableOn f (Ioi 0) := (integrable_robin_correction ht a z).integrableOn
  have he : IntegrableOn (fun w ↦ Real.exp (-(w * a))) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_right_iff (fun w ↦ Real.exp (-w)) 0 ha).2
      (by simpa only [zero_mul] using integrableOn_exp_neg_Ioi 0)
  have hg : IntegrableOn g (Ioi 0) := by
    change Integrable (fun w ↦ Real.exp (-a * w) * heatKernel t z)
      (volume.restrict (Ioi (0 : ℝ)))
    simpa only [neg_mul, mul_comm a] using he.mul_const (heatKernel t z)
  have hfg (w : ℝ) (hw : w ∈ Ioi (0 : ℝ)) : f w < g w :=
    mul_lt_mul_of_pos_left (heatKernel_lt_of_nonneg_of_lt ht hz (lt_add_of_pos_right z hw))
      (Real.exp_pos _)
  have hdiff : 0 < (∫ w in Ioi (0 : ℝ), g w - f w) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ (sub_pos.mpr (hfg w hw)).le)
      (hg.sub hf)).2
    have hset : Function.support (fun w ↦ g w - f w) ∩ Ioi 0 = Ioi 0 := by
      exact inter_eq_right.mpr fun w hw ↦ (sub_pos.mpr (hfg w hw)).ne'
    rw [hset, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub hg hf] at hdiff
  have hgint : (∫ w in Ioi (0 : ℝ), g w) = a⁻¹ * heatKernel t z := by
    have h := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0 ha
    simp only [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at h
    simp only [g, integral_mul_const, neg_mul, h]
  rw [hgint] at hdiff
  have hh := mul_lt_mul_of_pos_left (sub_pos.mp hdiff) ha
  rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hh

/-- For positive time every finite Robin parameter gives a kernel strictly larger than
the Dirichlet kernel, including when one endpoint lies on the wall. -/
theorem dirichletHeatKernel_lt_robinHeatKernel {t : ℝ≥0} (ht : t ≠ 0)
    (α : ℝ) (x y : ℝ≥0) : dirichletHeatKernel t x y < robinHeatKernel α t x y := by
  let a := α - 1 / 2
  let z : ℝ := x + y
  have hz : 0 ≤ z := add_nonneg x.coe_nonneg y.coe_nonneg
  have hbound : a * (∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t (z + w)) <
      heatKernel t z := by
    by_cases ha : 0 < a
    · exact robin_correction_lt ht ha hz
    · apply lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) ?_) (heatKernel_pos ht z)
      exact integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (heatKernel_nonneg _ _)
  have hsymm : (y : ℝ) + x = z := add_comm _ _
  rw [dirichletHeatKernel, robinHeatKernel, neumannHeatKernel, hsymm]
  change heatKernel t ((y : ℝ) - x) - heatKernel t z <
    heatKernel t ((y : ℝ) - x) + heatKernel t z -
      2 * a * (∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t (z + w))
  linarith only [hbound]

theorem robinHeatKernel_pos {t : ℝ≥0} (ht : t ≠ 0) (α : ℝ) (x y : ℝ≥0) :
    0 < robinHeatKernel α t x y :=
  (dirichletHeatKernel_nonneg t x y).trans_lt (dirichletHeatKernel_lt_robinHeatKernel ht α x y)

theorem robinHeatKernel_le_neumannHeatKernel_of_half_le {α : ℝ} (hα : 1 / 2 ≤ α)
    (t x y : ℝ≥0) : robinHeatKernel α t x y ≤ neumannHeatKernel t x y := by
  rw [robinHeatKernel]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hα))
    (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (heatKernel_nonneg _ _)))

private theorem heatKernel_image_ratio {t : ℝ≥0} (ht : t ≠ 0) (x y : ℝ) :
    heatKernel t (y + x) = heatKernel t (y - x) * Real.exp (-2 * x * y / (t : ℝ)) := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  simp only [heatKernel_apply]
  rw [mul_assoc (√(2 * Real.pi * (t : ℝ)))⁻¹, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The Neumann-to-Robin heat-kernel ratio is bounded uniformly over all
Robin parameters on interior endpoints bounded away from the wall. -/
theorem neumannHeatKernel_div_robinHeatKernel_le {t : ℝ≥0} (ht : t ≠ 0)
    (α : ℝ) {a x y : ℝ≥0} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    neumannHeatKernel t x y / robinHeatKernel α t x y ≤
      (1 + Real.exp (-2 * (a : ℝ) ^ 2 / (t : ℝ))) / (1 - Real.exp (-2 * (a : ℝ) ^ 2 / (t : ℝ))) := by
  have ha' : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let p := heatKernel t ((y : ℝ) - x)
  let e := Real.exp (-2 * (x : ℝ) * (y : ℝ) / (t : ℝ))
  let E := Real.exp (-2 * (a : ℝ) ^ 2 / (t : ℝ))
  have hp : 0 < p := heatKernel_pos ht _
  have hE : E < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by nlinarith only [sq_pos_of_pos ha']) ht'
  have he : e ≤ E := by
    apply Real.exp_le_exp.mpr
    have hxy : (a : ℝ) * a ≤ (x : ℝ) * y :=
      mul_le_mul (NNReal.coe_le_coe.mpr hx) (NNReal.coe_le_coe.mpr hy) a.coe_nonneg x.coe_nonneg
    exact div_le_div_of_nonneg_right (by linarith only [hxy]) ht'.le
  have hn : neumannHeatKernel t x y = p * (1 + e) := by
    rw [neumannHeatKernel, heatKernel_image_ratio ht, mul_add, mul_one]
  have hd : dirichletHeatKernel t x y = p * (1 - e) := by
    rw [dirichletHeatKernel, heatKernel_image_ratio ht, mul_sub, mul_one]
  have hd₀ : 0 < p * (1 - e) := mul_pos hp (sub_pos.mpr (he.trans_lt hE))
  have hnr : 0 ≤ neumannHeatKernel t x y := add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
  calc
    _ ≤ neumannHeatKernel t x y / dirichletHeatKernel t x y := by
      apply div_le_div_of_nonneg_left hnr (hd ▸ hd₀)
      exact (dirichletHeatKernel_lt_robinHeatKernel ht α x y).le
    _ = (1 + e) / (1 - e) := by rw [hn, hd, mul_div_mul_left _ _ hp.ne']
    _ ≤ _ := by
      exact div_le_div₀ (by dsimp only [E]; positivity : 0 ≤ 1 + E) (add_le_add (le_refl _) he)
        (sub_pos.mpr hE) (sub_le_sub_left he 1)

/-- The Robin kernel converges to the killed kernel as the boundary coefficient
tends to positive infinity. -/
theorem tendsto_robinHeatKernel_dirichlet (t x y : ℝ≥0) :
    Tendsto (fun α ↦ robinHeatKernel α t x y) atTop (𝓝 (dirichletHeatKernel t x y)) := by
  let z : ℝ := x + y
  let f (a w : ℝ) := Real.exp (-w) * heatKernel t (z + w / a)
  let P (w : ℝ) := Real.exp (-w) * heatKernel t z
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hlim : Tendsto (fun a : ℝ ↦ ∫ w, f a w ∂μ) atTop (𝓝 (∫ w, P w ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ Real.exp (-w) * heatKernel t 0)
      (Eventually.of_forall fun a ↦ (show Continuous (f a) by dsimp [f]; fun_prop).aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ ae_of_all _ fun w ↦ ?_) ((integrableOn_exp_neg_Ioi 0).mul_const _) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (heatKernel_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (heatKernel_le_at_zero _ _) (Real.exp_nonneg _)
    · apply ae_of_all
      intro w
      have h := (tendsto_inv_atTop_zero.const_mul w).const_add z
      have hc := ((continuous_heatKernel t).continuousAt (x := z)).tendsto
      simpa only [P, f, div_eq_mul_inv, mul_zero, add_zero, Function.comp_apply] using (hc.comp
        (by simpa only [mul_zero, add_zero] using h)).const_mul (Real.exp (-w))
  have hP : (∫ w, P w ∂μ) = heatKernel t z := by
    change (∫ w in Ioi (0 : ℝ), Real.exp (-w) * heatKernel t z) = _
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  have htrans (a : ℝ) (ha : 0 < a) :
      a * (∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t (z + w)) = ∫ w, f a w ∂μ := by
    have h := integral_comp_mul_left_Ioi (f a) 0 ha
    simp only [mul_zero, smul_eq_mul] at h
    change (∫ w in Ioi (0 : ℝ), f a (a*w)) = a⁻¹ * ∫ w, f a w ∂μ at h
    rw [show (fun w ↦ f a (a*w)) = (fun w ↦ Real.exp (-a*w) * heatKernel t (z+w)) from
      funext fun w ↦ by simp only [f, neg_mul, mul_div_cancel_left₀ _ ha.ne']]
      at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hm : Tendsto (fun α : ℝ ↦ α - 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ (-(1 / 2 : ℝ)) tendsto_id
  rw [hP] at hlim
  have h : Tendsto (fun α : ℝ ↦ neumannHeatKernel t x y - 2 * ∫ w, f (α - 1 / 2) w ∂μ)
      atTop (𝓝 (neumannHeatKernel t x y - 2 * heatKernel t z)) :=
    tendsto_const_nhds.sub ((hlim.comp hm).const_mul 2)
  have hD : neumannHeatKernel t x y - 2 * heatKernel t z = dirichletHeatKernel t x y := by
    simp only [neumannHeatKernel, dirichletHeatKernel, show (y : ℝ) + x = z from add_comm _ _]
    ring
  rw [hD] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with α hα
  rw [robinHeatKernel, ← htrans (α-1/2) (sub_pos.mpr hα), mul_assoc]

theorem robin_correction_le {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) (x y : ℝ≥0) :
    (∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t ((x : ℝ) + y + w)) ≤
      Real.exp (a ^ 2 * (t : ℝ)) * √(Real.pi * (t : ℝ)) * heatKernel t ((y : ℝ) - x) := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let c : ℝ := (4 * (t : ℝ))⁻¹
  let C := Real.exp (a ^ 2 * (t : ℝ)) * heatKernel t ((y : ℝ) - x)
  have hc : 0 < c := by dsimp [c]; positivity
  have hg := (integrable_exp_neg_mul_sq (b := c) hc).const_mul C
  have hbound (w : ℝ) (hw : 0 < w) :
      Real.exp (-a * w) * heatKernel t ((x : ℝ) + y + w) ≤ C * Real.exp (-c * w ^ 2) := by
    have hs : ((y : ℝ) - x) ^ 2 + w ^ 2 ≤ ((x : ℝ) + y + w) ^ 2 := by
      have hxy := mul_nonneg x.coe_nonneg y.coe_nonneg
      have hxw := mul_nonneg x.coe_nonneg hw.le
      have hyw := mul_nonneg y.coe_nonneg hw.le
      nlinarith only [hxy, hxw, hyw]
    have hquad : -a * w - w ^ 2 / (2 * (t : ℝ)) ≤ a ^ 2 * (t : ℝ) - c * w ^ 2 := by
      dsimp [c]
      have hden : 0 < 4 * (t : ℝ) := by positivity
      apply (le_of_mul_le_mul_right ?_ hden)
      field_simp
      nlinarith only [sq_nonneg (w + 2 * a * (t : ℝ))]
    have hdivide := div_le_div_of_nonneg_right (neg_le_neg hs)
      (show 0 ≤ 2 * (t : ℝ) by positivity)
    let X := -((x : ℝ) + y + w) ^ 2 / (2 * (t : ℝ))
    let Y := -((y : ℝ) - x) ^ 2 / (2 * (t : ℝ))
    let N := (√(2 * Real.pi * (t : ℝ)))⁻¹
    have hd : X ≤ Y - w ^ 2 / (2 * (t : ℝ)) := by
      rw [neg_add, add_div] at hdivide
      simpa only [X, Y, sub_eq_add_neg, neg_div] using hdivide
    have h : -a * w + X ≤ a ^ 2 * (t : ℝ) + Y + -c * w ^ 2 := by
      linarith only [hd, hquad]
    simp only [C, heatKernel_apply]
    change Real.exp (-a * w) * (N * Real.exp X) ≤
      Real.exp (a ^ 2 * (t : ℝ)) * (N * Real.exp Y) * Real.exp (-c * w ^ 2)
    calc
      _ = N * Real.exp (-a * w + X) := by rw [Real.exp_add]; ring
      _ ≤ N * Real.exp (a ^ 2 * (t : ℝ) + Y + -c * w ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by dsimp [N]; positivity)
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  calc
    _ ≤ ∫ w in Ioi (0 : ℝ), C * Real.exp (-c * w ^ 2) := by
      apply integral_mono_ae (integrable_robin_correction ht a _).integrableOn hg.integrableOn
      exact (ae_restrict_mem measurableSet_Ioi).mono hbound
    _ = _ := by
      rw [integral_const_mul, integral_gaussian_Ioi]
      have hp : Real.pi / c = 4 * (Real.pi * (t : ℝ)) := by
        dsimp [c]
        rw [div_inv_eq_mul]
        ring
      have hsqrt : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hp, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt]
      dsimp only [C]
      ring

/-- The absolute Robin correction to the reflected kernel. The comparison
constant vanishes as the time argument tends to zero. -/
theorem abs_robinHeatKernel_sub_neumannHeatKernel_le {t : ℝ≥0} (ht : t ≠ 0)
    (α : ℝ) (x y : ℝ≥0) : |robinHeatKernel α t x y - neumannHeatKernel t x y| ≤
      (2 * |α - 1 / 2| * Real.exp ((α - 1 / 2) ^ 2 * (t : ℝ)) * √(Real.pi * (t : ℝ))) *
        heatKernel t ((y : ℝ) - x) := by
  let a := α - 1 / 2
  let I := ∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t ((x : ℝ) + y + w)
  have hi : 0 ≤ I := integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (heatKernel_nonneg _ _)
  change |neumannHeatKernel t x y - 2 * a * I - neumannHeatKernel t x y| ≤ _
  rw [show neumannHeatKernel t x y - 2 * a * I - neumannHeatKernel t x y = -(2 * a * I) by ring,
    abs_neg, abs_mul, abs_mul, abs_of_nonneg hi, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_left (robin_correction_le ht a x y)
    (show 0 ≤ 2 * |a| by positivity)
  simpa only [← mul_assoc] using h

/-- A Gaussian upper bound for every Robin parameter, with an explicit time-dependent constant. -/
theorem robinHeatKernel_le_mul_full {t : ℝ≥0} (ht : t ≠ 0) (α : ℝ) (x y : ℝ≥0) :
    robinHeatKernel α t x y ≤
      (2 + 2 * |α - 1 / 2| * Real.exp ((α - 1 / 2) ^ 2 * (t : ℝ)) * √(Real.pi * (t : ℝ))) *
        heatKernel t ((y : ℝ) - x) := by
  let a := α - 1 / 2
  let I := ∫ w in Ioi (0 : ℝ), Real.exp (-a * w) * heatKernel t ((x : ℝ) + y + w)
  have hI : 0 ≤ I := integral_nonneg fun _ ↦
    mul_nonneg (Real.exp_nonneg _) (heatKernel_nonneg _ _)
  have h := mul_le_mul_of_nonneg_left (robin_correction_le ht a x y)
    (show 0 ≤ 2 * |a| by positivity)
  have h' := mul_le_mul_of_nonneg_right (neg_le_abs a) hI
  have hn := neumannHeatKernel_le_two_mul_full t x y
  change neumannHeatKernel t x y - 2 * a * I ≤
    (2 + 2 * |a| * Real.exp (a ^ 2 * (t : ℝ)) * √(Real.pi * (t : ℝ))) *
      heatKernel t ((y : ℝ) - x)
  change 2 * |a| * I ≤ _ at h
  nlinarith only [hn, h, h']

/-- The Robin bound can use a single comparison constant on a bounded time interval. -/
theorem robinHeatKernel_le_mul_full_of_le {t T : ℝ≥0} (ht : t ≠ 0) (htT : t ≤ T)
    (α : ℝ) (x y : ℝ≥0) : robinHeatKernel α t x y ≤
      (2 + 2 * |α - 1 / 2| * Real.exp ((α - 1 / 2) ^ 2 * (T : ℝ)) * √(Real.pi * (T : ℝ))) *
        heatKernel t ((y : ℝ) - x) := by
  refine (robinHeatKernel_le_mul_full ht α x y).trans ?_
  apply mul_le_mul_of_nonneg_right _ (heatKernel_nonneg _ _)
  apply add_le_add_right
  have htT' : (t : ℝ) ≤ (T : ℝ) := htT
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT' (sq_nonneg _)))
      (by positivity))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htT' Real.pi_pos.le))
    (Real.sqrt_nonneg _) (by positivity)

/-- Joint Borel measurability of the deterministic Robin formula, including at the wall. -/
theorem measurable_robinHeatKernel (α : ℝ) :
    Measurable (fun z : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ robinHeatKernel α z.1 z.2.1 z.2.2) := by
  simp only [robinHeatKernel, neumannHeatKernel, heatKernel_apply]
  have hcorr : Measurable (fun z : ℝ≥0 × ℝ≥0 × ℝ≥0 ↦
      ∫ w in Ioi (0 : ℝ), Real.exp (-(α - 1 / 2) * w) *
        ((√(2 * Real.pi * (z.1 : ℝ)))⁻¹ *
          Real.exp (-((z.2.1 : ℝ) + (z.2.2 : ℝ) + w) ^ 2 / (2 * (z.1 : ℝ))))) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  fun_prop

end HalfSpaceKPZ
