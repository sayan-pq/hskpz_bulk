module

public import HalfSpaceKPZ.Polymer.OConnellYorPartition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Cutting a finite O'Connell–Yor path at an intermediate time -/

public section

open MeasureTheory Real Set
open scoped Interval

namespace HalfSpaceKPZ.Polymer

private theorem continuous_oyPartition_start (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (t : ℝ) : Continuous (fun s ↦ oyPartition β f base k s t) :=
  (continuous_oyPartition base k).comp (f := fun s : ℝ ↦ (β,f,(s,t))) (by fun_prop)

private theorem oyPartition_succ_interval (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    oyPartition β f base (k+1) s t =
      ∫ v in s..t, exp (β*(f (base+(k+1)) v-f (base+(k+1)) s))*oyPartition β f base k v t := by
  rw [oyPartition_succ,intervalIntegral.integral_of_le hst,restrict_Ioo_eq_restrict_Ioc]

/-- Cutting a descending path at time `u` groups it by its level `base+j`
at the cut. The left and right factors use the same continuous line inputs. -/
theorem oyPartition_timeCut (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) :
    oyPartition β f base k s t =
      ∑ j ∈ Finset.range (k+1),
        oyPartition β f (base+j) (k-j) s u * oyPartition β f base j u t := by
  induction k generalizing s with
  | zero =>
    simp only [zero_add,Finset.sum_range_one,Nat.sub_zero,add_zero,oyPartition_zero,← exp_add]
    congr 1
    ring
  | succ k ih =>
    let L := f (base+(k+1))
    let E (s v : ℝ) := exp (β*(L v-L s))
    let H (s v : ℝ) := E s v * oyPartition β f base k v t
    let G (j : ℕ) (v : ℝ) := E s v * oyPartition β f (base+j) (k-j) v u *
      oyPartition β f base j u t
    have hE (s : ℝ) : Continuous (E s) :=
      continuous_exp.comp (continuous_const.mul (L.continuous.sub continuous_const))
    have hH (s : ℝ) : Continuous (H s) :=
      (hE s).mul (continuous_oyPartition_start β f base k t)
    have hG (j : ℕ) : Continuous (G j) :=
      ((hE s).mul (continuous_oyPartition_start β f (base+j) (k-j) u)).mul continuous_const
    have hSplit : (∫ v in s..t, H s v) = (∫ v in s..u, H s v)+(∫ v in u..t, H s v) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hH s).intervalIntegrable _ _) ((hH s).intervalIntegrable _ _)).symm
    have hUpper : (∫ v in u..t, H s v) = E s u * oyPartition β f base (k+1) u t := by
      rw [oyPartition_succ_interval β f base k hut,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v _
      change E s v * oyPartition β f base k v t = E s u * (E u v * oyPartition β f base k v t)
      rw [← mul_assoc]
      congr 1
      unfold E
      rw [← exp_add]
      congr 1
      ring
    have hLower : (∫ v in s..u, H s v) =
        ∑ j ∈ Finset.range (k+1), oyPartition β f (base+j) (k+1-j) s u *
          oyPartition β f base j u t := by
      calc
        _ = ∫ v in s..u, ∑ j ∈ Finset.range (k+1), G j v := by
          apply intervalIntegral.integral_congr
          intro v hv
          have hvu : v ≤ u := (by simpa only [uIcc_of_le hsu] using hv : v ∈ Icc s u).2
          unfold H G
          simp only [ih hvu,Finset.mul_sum,mul_assoc]
        _ = ∑ j ∈ Finset.range (k+1), ∫ v in s..u, G j v := by
          exact intervalIntegral.integral_finsetSum (fun j _ ↦ (hG j).intervalIntegrable _ _)
        _ = _ := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j ≤ k := by simpa using Finset.mem_range.mp hj
          have hkj : k+1-j = (k-j)+1 := by omega
          have hbase : base+j+((k-j)+1) = base+(k+1) := by omega
          rw [hkj,oyPartition_succ_interval β f (base+j) (k-j) hsu,hbase,
            ← intervalIntegral.integral_mul_const]
    rw [oyPartition_succ_interval β f base k (hsu.trans hut)]
    change (∫ v in s..t, H s v) = _
    rw [hSplit,hLower,hUpper]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [Nat.sub_self,oyPartition_zero]

/-- A prescribed intermediate line gives a lower bound by the product
of the two restricted partition functions. -/
theorem oyPartition_mul_le_of_timeCut (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k j : ℕ)
    (hj : j ≤ k) {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) :
    oyPartition β f (base+j) (k-j) s u * oyPartition β f base j u t ≤
      oyPartition β f base k s t := by
  rw [oyPartition_timeCut β f base k hsu hut]
  apply Finset.single_le_sum (f := fun i ↦
    oyPartition β f (base+i) (k-i) s u * oyPartition β f base i u t)
  · intro i _
    exact mul_nonneg (oyPartition_nonneg β f (base+i) (k-i) s u)
      (oyPartition_nonneg β f base i u t)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)

/-- The free energy is superadditive through a prescribed intermediate
line at strict intermediate times. -/
theorem log_oyPartition_add_le_of_timeCut (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (base k j : ℕ)
    (hj : j ≤ k) {s u t : ℝ} (hsu : s < u) (hut : u < t) :
    log (oyPartition β f (base+j) (k-j) s u) + log (oyPartition β f base j u t) ≤
      log (oyPartition β f base k s t) := by
  have hL := (oyPartition_pos β f (base+j) (k-j) hsu).ne'
  have hR := (oyPartition_pos β f base j hut).ne'
  rw [← log_mul hL hR]
  exact log_le_log (mul_pos (oyPartition_pos β f (base+j) (k-j) hsu)
    (oyPartition_pos β f base j hut)) (oyPartition_mul_le_of_timeCut β f base k j hj hsu.le hut.le)

end HalfSpaceKPZ.Polymer
