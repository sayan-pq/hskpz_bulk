module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceRates
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFilter
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Deterministic narrow-wedge entrance scales of the OY shapes -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Constant zero environment for the entrance offsets. -/
@[expose] def oyEntranceZeroDrivers : ℕ → C(ℝ,ℝ) := fun _ ↦ 0

private theorem continuous_oyEntrance_scaledDrivers (f : ℕ → C(ℝ,ℝ)) :
    Continuous (fun t : ℝ ↦ oyScaledLines 1 t f) := by
  apply continuous_pi
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ ↦ 1*f j (p.1*p.2))
  fun_prop

/-- The actual OY log ratios have the deterministic zero-driver
coordinates at unit time as their finite entrance offsets. -/
theorem tendsto_oyRankedLogPartition_sub_log_entrance (n : ℕ) (i : Fin (n+1))
    (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0) :
    Tendsto (fun t ↦ oyRankedLogPartition n 1 f i t-((n:ℝ)-2*i.val)*log t) (𝓝[>] 0)
      (𝓝 (oyRankedLogPartition n 1 oyEntranceZeroDrivers i 1)) := by
  have hPath : oyScaledLines 1 0 f = oyEntranceZeroDrivers := by
    funext j
    apply ContinuousMap.ext
    intro s
    change 1*f j (0*s) = 0
    simp only [zero_mul,h₀,mul_zero]
  have hC := (continuous_oyRankedLogPartition n 1 i).comp
    ((continuous_oyEntrance_scaledDrivers f).prodMk (continuous_const (y := (⟨1,zero_lt_one⟩ : Ioi (0:ℝ)))))
  have hT := hC.continuousAt (x := (0:ℝ)) |>.tendsto
  change Tendsto (fun t ↦ oyRankedLogPartition n 1 (oyScaledLines 1 t f) i 1) (𝓝 0)
    (𝓝 (oyRankedLogPartition n 1 (oyScaledLines 1 0 f) i 1)) at hT
  rw [hPath] at hT
  apply (hT.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hd := oyRankedLogPartition_dilation n i ht 1 f (t := 1) zero_lt_one
  rw [mul_one] at hd
  linarith

theorem oyPartition_zeroDriver (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    oyPartition 1 oyEntranceZeroDrivers base k s t = (t-s)^k/(k.factorial:ℝ) := by
  rw [← oyPartition_zero_temperature oyEntranceZeroDrivers base k hst]
  induction k generalizing s t with
  | zero => simp only [oyPartition_zero,oyEntranceZeroDrivers,zero_apply,sub_self,mul_zero,exp_zero]
  | succ k ih =>
    rw [oyPartition_succ,oyPartition_succ]
    simp only [oyEntranceZeroDrivers,zero_apply,sub_self,mul_zero,exp_zero,one_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ih hu.2.le

private theorem oyRankedPartition_zeroDriver_empty (n : ℕ) :
    oyRankedPartition n 0 1 oyEntranceZeroDrivers 1 = 1 := by
  rw [oyRankedPartition,← det_oyPartition_eq_nonintersecting 1 oyEntranceZeroDrivers n _ _ zero_le_one
    (fun j ↦ j.elim0),Matrix.det_fin_zero]

private theorem oyRankedPartition_zeroDriver_full (n : ℕ) :
    oyRankedPartition n (n+1) 1 oyEntranceZeroDrivers 1 = 1 := by
  rw [oyRankedPartition_full_eq_expSum n _ (fun _ ↦ rfl)]
  simp only [oyEntranceZeroDrivers,zero_apply,Finset.sum_const_zero,exp_zero]

private theorem oyRankedPartition_zeroDriver_one (n : ℕ) :
    oyRankedPartition n 1 1 oyEntranceZeroDrivers 1 = ((n.factorial:ℝ))⁻¹ := by
  let a := oyConsecutiveParticleConfiguration 1 0
  let b := oyConsecutiveParticleConfiguration 1 (n+1-1)
  have hb (j : Fin 1) : b.level j ≤ n := by
    rw [Fin.eq_zero j]
    change n+1-1+0 ≤ n
    omega
  change oyNonintersectingLinePartition 1 oyEntranceZeroDrivers n a b 0 1 = _
  rw [← det_oyPartition_eq_nonintersecting 1 oyEntranceZeroDrivers n a b zero_le_one hb,Matrix.det_fin_one]
  have hA : a.level 0 = 0 := rfl
  have hB : b.level 0 = n := by
    change n+1-1+0 = n
    omega
  simp only [Matrix.of_apply,hA,hB,zero_le,ite_true,Nat.sub_self,Nat.sub_zero,
    oyPartition_zeroDriver 0 n zero_le_one,sub_zero,one_pow,one_div]

private theorem oyRankedPartition_zeroDriver_two_in_three :
    oyRankedPartition 2 2 1 oyEntranceZeroDrivers 1 = (1:ℝ)/2 := by
  let a := oyConsecutiveParticleConfiguration 2 0
  let b := oyConsecutiveParticleConfiguration 2 1
  have hb (j : Fin 2) : b.level j ≤ 2 := by
    change 1+j.val ≤ 2
    omega
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if a.level i ≤ b.level j then
    oyPartition 1 oyEntranceZeroDrivers (2-b.level j) (b.level j-a.level i) 0 1 else 0
  change oyNonintersectingLinePartition 1 oyEntranceZeroDrivers 2 a b 0 1 = _
  rw [← det_oyPartition_eq_nonintersecting 1 oyEntranceZeroDrivers 2 a b zero_le_one hb]
  change A.det = _
  have h00 : A 0 0 = oyPartition 1 oyEntranceZeroDrivers 1 1 0 1 := rfl
  have h01 : A 0 1 = oyPartition 1 oyEntranceZeroDrivers 0 2 0 1 := rfl
  have h10 : A 1 0 = oyPartition 1 oyEntranceZeroDrivers 1 0 0 1 := rfl
  have h11 : A 1 1 = oyPartition 1 oyEntranceZeroDrivers 0 1 0 1 := rfl
  rw [Matrix.det_fin_two,h00,h01,h10,h11]
  simp only [oyPartition_zeroDriver _ _ zero_le_one,sub_zero,one_pow]
  norm_num [Nat.factorial_succ]

/-- The zero-driver lower row has zero offsets at width two. -/
theorem oyEntranceOffset_rankTwo (i : Fin 2) :
    oyRankedLogPartition 1 1 oyEntranceZeroDrivers i 1 = 0 := by
  have hOne : oyRankedPartition 1 1 1 oyEntranceZeroDrivers 1 = 1 := by
    rw [oyRankedPartition_zeroDriver_one]
    norm_num
  fin_cases i
  · change log (oyRankedPartition 1 1 1 oyEntranceZeroDrivers 1)-log (oyRankedPartition 1 0 1 oyEntranceZeroDrivers 1) = 0
    rw [hOne,oyRankedPartition_zeroDriver_empty,sub_self]
  · change log (oyRankedPartition 1 2 1 oyEntranceZeroDrivers 1)-log (oyRankedPartition 1 1 1 oyEntranceZeroDrivers 1) = 0
    rw [hOne,oyRankedPartition_zeroDriver_full,sub_self]

/-- At width three the deterministic offsets are `−log 2`, `0`, `log 2`. -/
theorem oyEntranceOffset_rankThree (i : Fin 3) :
    oyRankedLogPartition 2 1 oyEntranceZeroDrivers i 1 = (![(-log 2),0,log 2] : Fin 3 → ℝ) i := by
  have hOne : oyRankedPartition 2 1 1 oyEntranceZeroDrivers 1 = (1:ℝ)/2 := by
    rw [oyRankedPartition_zeroDriver_one]
    norm_num [Nat.factorial_succ]
  fin_cases i
  · change log (oyRankedPartition 2 1 1 oyEntranceZeroDrivers 1)-log (oyRankedPartition 2 0 1 oyEntranceZeroDrivers 1) = -log 2
    rw [hOne,oyRankedPartition_zeroDriver_empty,log_one,sub_zero,one_div,log_inv]
  · change log (oyRankedPartition 2 2 1 oyEntranceZeroDrivers 1)-log (oyRankedPartition 2 1 1 oyEntranceZeroDrivers 1) = 0
    rw [hOne,oyRankedPartition_zeroDriver_two_in_three,sub_self]
  · change log (oyRankedPartition 2 3 1 oyEntranceZeroDrivers 1)-log (oyRankedPartition 2 2 1 oyEntranceZeroDrivers 1) = log 2
    rw [oyRankedPartition_zeroDriver_full,oyRankedPartition_zeroDriver_two_in_three,log_one,one_div,log_inv,zero_sub,neg_neg]

end HalfSpaceKPZ.Polymer
