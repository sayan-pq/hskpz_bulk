module

public import HalfSpaceKPZ.Heat.SquareConvolution
public import HalfSpaceKPZ.Heat.TimeSimplex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Iterated bounds for the full-space heat-kernel chaos integrands -/

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- Squared heat-kernel chain integrated over `n` intermediate time and space coordinates. -/
@[expose] noncomputable def fullSHEChainSquareIntegral : ℕ → ℝ → ℝ → ℝ
  | 0, T, z => heatKernel T.toNNReal z ^ 2
  | n + 1, T, z => ∫ u in Ioo (0 : ℝ) T, ∫ w,
      heatKernel u.toNNReal w ^ 2 * fullSHEChainSquareIntegral n (T - u) (z - w)

theorem heatKernelSquareMass_eq {u : ℝ} (hu : 0 < u) :
    heatKernelSquareMass u.toNNReal = (2 * √Real.pi)⁻¹ * u ^ ((1 / 2 : ℝ) - 1) := by
  rw [heatKernelSquareMass, Real.coe_toNNReal _ hu.le, Real.sqrt_mul Real.pi_pos.le, ← mul_assoc,
    mul_inv, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hu.le, Real.sqrt_eq_rpow u]

/-- The full-space iterated space-time square integral factors into a heat kernel
and the time-simplex weight with one inverse square-root singularity per gap. -/
theorem fullSHEChainSquareIntegral_eq (n : ℕ) {T : ℝ} (hT : 0 < T) (z : ℝ) :
    fullSHEChainSquareIntegral n T z =
      (2 * √Real.pi)⁻¹ ^ (n + 1) * heatKernel (T.toNNReal / 2) z *
        timeGapIntegral (1 / 2) (List.replicate n (1 / 2)) T := by
  let A := (2 * √Real.pi)⁻¹
  induction n generalizing T z with
  | zero =>
    rw [fullSHEChainSquareIntegral, heatKernel_sq (Real.toNNReal_pos.mpr hT).ne',
      heatKernelSquareMass_eq hT, zero_add, pow_one, List.replicate_zero, timeGapIntegral]
    ring
  | succ n ih =>
    rw [fullSHEChainSquareIntegral, List.replicate_succ, timeGapIntegral]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu₀ : 0 < u := hu.1
    have hu₁ : 0 < T - u := sub_pos.mpr hu.2
    have hn₀ : u.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hu₀).ne'
    have hn₀₂ : u.toNNReal / 2 ≠ 0 := by positivity
    have hn₁₂ : (T - u).toNNReal / 2 ≠ 0 := by positivity
    have hadd : u.toNNReal / 2 + (T - u).toNNReal / 2 = T.toNNReal / 2 := by
      apply NNReal.eq
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ hu₀.le,
        Real.coe_toNNReal _ hu₁.le, Real.coe_toNNReal _ hT.le]
      ring
    let b := timeGapIntegral (1 / 2) (List.replicate n (1 / 2)) (T - u)
    change (∫ w, heatKernel u.toNNReal w ^ 2 * fullSHEChainSquareIntegral n (T - u) (z - w)) =
      A ^ (n + 1 + 1) * heatKernel (T.toNNReal / 2) z * (u ^ ((1 / 2 : ℝ) - 1) * b)
    simp_rw [ih hu₁, heatKernel_sq hn₀, heatKernelSquareMass_eq hu₀]
    have hfun : (fun w ↦ (A * u ^ ((1 / 2 : ℝ) - 1) * heatKernel (u.toNNReal / 2) w) *
        (A ^ (n + 1) * heatKernel ((T - u).toNNReal / 2) (z - w) * b)) =
        (fun w ↦ (A ^ (n + 1 + 1) * (u ^ ((1 / 2 : ℝ) - 1) * b)) *
          (heatKernel (u.toNNReal / 2) w * heatKernel ((T - u).toNNReal / 2) (z - w))) := by
      funext w
      rw [pow_succ A (n + 1)]
      ring
    rw [hfun, integral_const_mul, integral_heatKernel_mul hn₀₂ hn₁₂, hadd]
    ring

private theorem fullSHEChainSquareStep_eq (n : ℕ) {s u t : ℝ} (hsu : s < u) (hut : u < t)
    (x w y : ℝ) :
    heatKernel (u - s).toNNReal (w - x) ^ 2 * fullSHEChainSquareIntegral n (t - u) (y - w) =
      ((2 * √Real.pi)⁻¹ ^ (n + 2) * (u - s) ^ ((1 / 2 : ℝ) - 1) *
        timeGapIntegral (1 / 2) (List.replicate n (1 / 2)) (t - u)) *
      (heatKernel ((u - s).toNNReal / 2) (w - x) * heatKernel ((t - u).toNNReal / 2) (y - w)) := by
  rw [heatKernel_sq (Real.toNNReal_pos.mpr (sub_pos.mpr hsu)).ne',
    heatKernelSquareMass_eq (sub_pos.mpr hsu), fullSHEChainSquareIntegral_eq n (sub_pos.mpr hut),
    pow_succ _ (n + 1)]
  ring

/-- The spatial marginal at the first insertion is integrable and has an explicit
time density. This also controls Fubini for the full product measure. -/
theorem integrable_fullSHEChainSquareStep (n : ℕ) {s t : ℝ} (hst : s < t) (x y : ℝ) :
    Integrable fun z : ℝ × ℝ ↦ if z.2 ∈ Set.Ioo s t then
      heatKernel (z.2 - s).toNNReal (z.1 - x) ^ 2 *
        fullSHEChainSquareIntegral n (t - z.2) (y - z.1)
      else 0 := by
  let F (z : ℝ × ℝ) := if z.2 ∈ Set.Ioo s t then
    heatKernel (z.2 - s).toNNReal (z.1 - x) ^ 2 *
      fullSHEChainSquareIntegral n (t - z.2) (y - z.1) else 0
  let G (z : ℝ × ℝ) := if z.2 ∈ Set.Ioo s t then
    heatKernel (z.2 - s).toNNReal (z.1 - x) ^ 2 *
      ((2 * √Real.pi)⁻¹ ^ (n + 1) * heatKernel ((t - z.2).toNNReal / 2) (y - z.1) *
        ((t - z.2) ^ (((n : ℝ) + 1) / 2 - 1) *
          (Real.Gamma (1 / 2) ^ (n + 1) / Real.Gamma (((n : ℝ) + 1) / 2))))
    else 0
  have heq : F = G := by
    funext z
    by_cases hz : z.2 ∈ Set.Ioo s t
    · simp only [F, G, ite_eq_left hz, fullSHEChainSquareIntegral_eq n (sub_pos.mpr hz.2),
        timeGapIntegral_half_eq n (sub_pos.mpr hz.2)]
    · simp only [F, G, ite_eq_right hz]
  have hm : Measurable F := by
    rw [heq]
    refine Measurable.ite (measurable_snd measurableSet_Ioo) ?_ measurable_const
    simp only [heatKernel_apply, Real.coe_toNNReal']
    fun_prop
  change Integrable F ((volume : Measure ℝ).prod volume)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ Set.Ioo s t
    · simp only [F, ite_eq_left hu]
      simp_rw [fullSHEChainSquareStep_eq n hu.1 hu.2 x _ y]
      refine (integrable_heatKernel_between ?_ ?_ x y).const_mul _
      · exact ne_of_gt (div_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hu.1)) (by norm_num))
      · exact ne_of_gt (div_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hu.2)) (by norm_num))
    · simpa only [F, ite_eq_right hu, Pi.zero_def] using (integrable_zero (α := ℝ) ℝ volume)
  · let b : ℝ := ((n : ℝ) + 1) / 2
    let C := (2 * √Real.pi)⁻¹ ^ (n + 2) * heatKernel ((t - s).toNNReal / 2) (y - x) *
      (Real.Gamma (1 / 2) ^ (n + 1) / Real.Gamma b)
    have htime := integrableOn_rpow_mul_sub_rpow (a := 1 / 2) (b := b)
      (by norm_num) (by dsimp [b]; positivity) (sub_pos.mpr hst)
    rw [IntegrableOn, restrict_Ioo_eq_restrict_Ioc, ← IntegrableOn,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hst.le)] at htime
    have htime' := (htime.comp_sub_right s).1
    rw [zero_add, sub_add_cancel] at htime'
    have hh := IntegrableOn.integrable_indicator ((htime'.mono_set Ioo_subset_Ioc_self).const_mul C)
      measurableSet_Ioo
    refine hh.congr (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Set.Ioo s t
    · rw [indicator_of_mem hu]
      simp only [F, ite_eq_left hu]
      simp_rw [fullSHEChainSquareStep_eq n hu.1 hu.2 x _ y]
      have hK (w : ℝ) : 0 ≤
          ((2 * √Real.pi)⁻¹ ^ (n + 2) * (u - s) ^ ((1 / 2 : ℝ) - 1) *
            timeGapIntegral (1 / 2) (List.replicate n (1 / 2)) (t - u)) *
          (heatKernel ((u - s).toNNReal / 2) (w - x) *
            heatKernel ((t - u).toNNReal / 2) (y - w)) := by
        rw [timeGapIntegral_half_eq n (sub_pos.mpr hu.2)]
        have hΓ : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
        have hΓ' : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
        have h₁ := heatKernel_nonneg ((u - s).toNNReal / 2) (w - x)
        have h₂ := heatKernel_nonneg ((t - u).toNNReal / 2) (y - w)
        have hsu := sub_pos.mpr hu.1
        have hut := sub_pos.mpr hu.2
        positivity
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hK _)]
      have ha : (u - s).toNNReal / 2 ≠ 0 :=
        ne_of_gt (div_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hu.1)) (by norm_num))
      have hb : (t - u).toNNReal / 2 ≠ 0 :=
        ne_of_gt (div_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hu.2)) (by norm_num))
      have hadd : (u - s).toNNReal / 2 + (t - u).toNNReal / 2 = (t - s).toNNReal / 2 := by
        apply NNReal.eq
        simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat,
          Real.coe_toNNReal _ (sub_nonneg.mpr hu.1.le),
          Real.coe_toNNReal _ (sub_nonneg.mpr hu.2.le), Real.coe_toNNReal _ (sub_nonneg.mpr hst.le)]
        ring
      rw [integral_const_mul, integral_heatKernel_between ha hb, hadd,
        timeGapIntegral_half_eq n (sub_pos.mpr hu.2)]
      rw [show t - s - (u - s) = t - u by ring]
      dsimp only [C, b]
      ring
    · simp only [F, ite_eq_right hu, indicator_of_notMem hu, norm_zero, integral_zero]

/-- The iterated squared full-space kernel bounds are summable in the number of
noise coordinates, even with an additional fixed geometric factor. -/
theorem summable_pow_mul_fullSHEChainSquareIntegral (C : ℝ) (hC : 0 ≤ C)
    {T : ℝ} (hT : 0 < T) (z : ℝ) :
    Summable (fun n : ℕ ↦ C ^ n * fullSHEChainSquareIntegral n T z) := by
  let A := (2 * √Real.pi)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hs := (summable_pow_mul_timeGapIntegral_half (C * A) (mul_nonneg hC hA) hT).mul_left
    (A * heatKernel (T.toNNReal / 2) z)
  refine hs.congr fun n ↦ ?_
  rw [fullSHEChainSquareIntegral_eq n hT, mul_pow, pow_succ]
  dsimp only [A]
  ring

end HalfSpaceKPZ
