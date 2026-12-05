module

public import HalfSpaceKPZ.Polymer.OConnellYorPartition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Ordered source increments of the positive-temperature finite polymer -/

public section

open MeasureTheory Real Set
open scoped Interval

namespace HalfSpaceKPZ.Polymer

private theorem continuous_oyPartition_first_time (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (y : ℝ) :
    Continuous (fun s ↦ oyPartition β f base k s y) :=
  (continuous_oyPartition base k).comp (f := fun s : ℝ ↦ (β,f,(s,y))) (by fun_prop)

/-- The two-by-two endpoint determinant of a finite positive-temperature
O’Connell–Yor partition is nonnegative for ordered initial and terminal times. -/
theorem oyPartition_endpoint_det_nonneg (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s r y z : ℝ} (hsr : s ≤ r) (hry : r ≤ y) (hyz : y ≤ z) :
    oyPartition β f base k s z * oyPartition β f base k r y ≤
      oyPartition β f base k s y * oyPartition β f base k r z := by
  induction k generalizing s r y z with
  | zero =>
    rw [oyPartition_zero,oyPartition_zero,oyPartition_zero,oyPartition_zero,← exp_add,← exp_add]
    apply le_of_eq
    congr 1
    ring
  | succ k ih =>
    let A (u : ℝ) := exp (β*f (base+(k+1)) u)
    let B (u v : ℝ) := A u*oyPartition β f base k u v
    let J (u v w : ℝ) := ∫ t in u..v, B t w
    have hA (u : ℝ) : 0 < A u := exp_pos _
    have cA : Continuous A := continuous_exp.comp ((f (base+(k+1))).continuous.const_mul β)
    have cB (v : ℝ) : Continuous (fun t ↦ B t v) := cA.mul (continuous_oyPartition_first_time β f base k v)
    have hB (u v : ℝ) : 0 ≤ B u v := mul_nonneg (hA u).le (oyPartition_nonneg β f base k u v)
    have hJ {u v : ℝ} (w : ℝ) (h : u ≤ v) : 0 ≤ J u v w :=
      intervalIntegral.integral_nonneg h fun t _ ↦ hB t w
    have hCut (x w : ℝ) : J s w x = J s r x + J r w x :=
      (intervalIntegral.integral_add_adjacent_intervals ((cB x).intervalIntegrable _ _)
        ((cB x).intervalIntegrable _ _)).symm
    have hEnd : J r z z = J r y z + J y z z :=
      (intervalIntegral.integral_add_adjacent_intervals ((cB z).intervalIntegrable _ _)
        ((cB z).intervalIntegrable _ _)).symm
    have hEval {u v : ℝ} (huv : u ≤ v) : oyPartition β f base (k+1) u v = (A u)⁻¹ * J u v v := by
      unfold J
      rw [oyPartition_succ,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le huv]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      dsimp only [B,A]
      rw [← mul_assoc,← Real.exp_neg,← Real.exp_add]
      congr 2
      ring
    have hPoint {v : ℝ} (hv : v ∈ Icc r y) : J s r z * B v y ≤ J s r y * B v z := by
      unfold J
      rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_mono_on hsr ((cB z).mul continuous_const |>.intervalIntegrable _ _)
        ((cB y).mul continuous_const |>.intervalIntegrable _ _)
      intro t ht
      have h := ih (ht.2.trans hv.1) hv.2 hyz
      change (A t*oyPartition β f base k t z)*(A v*oyPartition β f base k v y) ≤
        (A t*oyPartition β f base k t y)*(A v*oyPartition β f base k v z)
      simpa only [mul_mul_mul_comm] using mul_le_mul_of_nonneg_left h (mul_nonneg (hA t).le (hA v).le)
    have hMiddle : J s r z*J r y y ≤ J s r y*J r y z := by
      change J s r z*(∫ v in r..y, B v y) ≤ J s r y*(∫ v in r..y, B v z)
      rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hry
        ((continuous_const.mul (cB y)).intervalIntegrable _ _)
        ((continuous_const.mul (cB z)).intervalIntegrable _ _) (fun _ hv ↦ hPoint hv)
    have hFull : J s r z*J r y y ≤ J s r y*J r z z :=
      hMiddle.trans (mul_le_mul_of_nonneg_left (by rw [hEnd]; linarith [hJ z hyz]) (hJ y hsr))
    rw [hEval (hsr.trans (hry.trans hyz)),hEval hry,hEval (hsr.trans hry),hEval (hry.trans hyz),
      mul_mul_mul_comm (A s)⁻¹ (J s z z) (A r)⁻¹ (J r y y),
      mul_mul_mul_comm (A s)⁻¹ (J s y y) (A r)⁻¹ (J r z z)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr (hA s).le) (inv_nonneg.mpr (hA r).le))
    rw [hCut z z,hCut y y,add_mul,add_mul,mul_comm (J r z z) (J r y y),
      add_le_add_iff_right]
    exact hFull

end HalfSpaceKPZ.Polymer
