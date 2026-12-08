import AggarwalHuang.TallRectangleHolderIteration

/-!
# Aspect ratios of the improved Hölder induction

The exact rank ratios satisfy the two conditions in Proposition 14.6.
At each step the effective aspect can be raised to the lower endpoint
of the allowed shrinkage exponent.
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def tallHolderAspect (q r : ℕ) : ℝ := (tallHolderAspectRoot q r : ℝ)^2

theorem tallHolderAspect_mass (q r : ℕ) :
    (tallHolderAspect q r)^(3/2:ℝ) = (tallHolderAspectRoot q r:ℝ)^3 := by
  unfold tallHolderAspect
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _),
    show (((2:ℕ):ℝ)*(3/2:ℝ))=3 by norm_num]
  exact Real.rpow_natCast _ 3

private theorem cast_holder_root_sq (q d : ℕ) :
    (((q^((2:ℕ)^d):ℕ):ℝ)^2) = (q:ℝ)^((2:ℝ)^d*2) := by
  rw [Nat.cast_pow,← Real.rpow_natCast (x := (q:ℝ)^((2:ℕ)^d)) 2,
    ← Real.rpow_natCast (x := (q:ℝ)) ((2:ℕ)^d),← Real.rpow_mul (Nat.cast_nonneg _)]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

theorem tallHolderAspect_eq_rpow (q : ℕ) {r : ℕ} (hr : r ≤ 6) :
    tallHolderAspect q r = (tallExactAspect q)^((2:ℝ)^(-(250*(r:ℤ)))) := by
  have hM : (4000-250*r)+250*r = 4000 := by omega
  have hEq : ((2:ℝ)^4000)*((2:ℝ)^(-(250*(r:ℤ)))) = (2:ℝ)^(4000-250*r) := calc
    _ = (2:ℝ)^((4000-250*r)+250*r)*((2:ℝ)^(-(250*(r:ℤ)))) := by rw [hM]
    _ = _ := by
      rw [pow_add,zpow_neg,show 250*(r:ℤ)=((250*r:ℕ):ℤ) by push_cast; rfl,
        zpow_natCast,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  have hExact : tallExactAspect q = (q:ℝ)^((2:ℝ)^4000*2) := by
    have hRoot : tallExactAspectRoot q = q^((2:ℕ)^4000) := by
      with_unfolding_all rfl
    rw [tallExactAspect,hRoot,cast_holder_root_sq]
  unfold tallHolderAspect tallHolderAspectRoot
  rw [cast_holder_root_sq,hExact,← Real.rpow_mul (Nat.cast_nonneg _)]
  apply congrArg (fun d : ℝ => (q : ℝ)^d)
  rw [mul_comm ((2:ℝ)^4000) 2, mul_assoc, hEq, mul_comm]

theorem tallHolderAspect_step (q : ℕ) {r : ℕ} (hr : r < 6) :
    tallHolderAspect q (r+1) = (tallHolderAspect q r)^((2:ℝ)^(-(250:ℤ))) := by
  have hL : 0 ≤ tallExactAspect q := sq_nonneg _
  rw [tallHolderAspect_eq_rpow q (Nat.succ_le_of_lt hr),tallHolderAspect_eq_rpow q (Nat.le_of_lt hr),
    ← Real.rpow_mul hL,
    ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  congr 2
  push_cast
  ring

theorem tallHolderRank_step_count (q k : ℕ) {r : ℕ} (hr : r < 6) :
    ⌈(tallHolderAspect q r)^(3*((2:ℝ)^(-(250:ℤ)))/2)*(k:ℝ)⌉₊ =
      tallHolderRank q (r+1) k := by
  have hE : 0 ≤ tallHolderAspect q r := sq_nonneg _
  rw [show 3*((2:ℝ)^(-(250:ℤ)))/2 = ((2:ℝ)^(-(250:ℤ)))*(3/2) by ring,
    Real.rpow_mul hE,← tallHolderAspect_step q hr,
    tallHolderAspect_mass,tallHolderRank,← Nat.cast_pow,← Nat.cast_mul,Nat.ceil_natCast]

/-- The exact ranks also meet the lower cutoff on the new density event. -/
theorem tallHolderAspect_step_cutoff {q r : ℕ} (hq : 1 ≤ q) (hr : r < 6) :
    (tallExactAspect q)^(6*tallHolderCutoff r*tallRectangleChi) ≤
      (tallHolderAspect q r)^(3*((2:ℝ)^(-(250:ℤ)))/2) := by
  have hE : 0 ≤ tallHolderAspect q r := sq_nonneg _
  have hL : 0 ≤ tallExactAspect q := sq_nonneg _
  rw [show 3*((2:ℝ)^(-(250:ℤ)))/2 = ((2:ℝ)^(-(250:ℤ)))*(3/2) by ring,
    Real.rpow_mul hE,← tallHolderAspect_step q hr,
    tallHolderAspect_eq_rpow q (Nat.succ_le_of_lt hr),← Real.rpow_mul hL]
  apply Real.rpow_le_rpow_of_exponent_le (tallExactAspect_one_le hq)
  have hS : tallHolderCutoff r ≤ (4:ℝ)^6 :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hr)
  have hχ : 0 < tallRectangleChi := by unfold tallRectangleChi; positivity
  have h₁ : 6*tallHolderCutoff r*tallRectangleChi ≤ (2:ℝ)^15*tallRectangleChi := by
    have h := mul_le_mul_of_nonneg_right hS hχ.le
    nlinarith only [h,show (6:ℝ)*4^6 ≤ 2^15 by norm_num,hχ.le]
  have h₂ : (2:ℝ)^15*tallRectangleChi ≤ (2:ℝ)^(-(1500:ℤ)) := by
    unfold tallRectangleChi
    rw [← zpow_natCast (2:ℝ) 15,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide : (15:ℤ)-5000 ≤ -1500)
  have h₃ : (2:ℝ)^(-(1500:ℤ)) ≤ (2:ℝ)^(-(250*(((r+1:ℕ):ℤ)))) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact (h₁.trans (h₂.trans h₃)).trans (le_mul_of_one_le_right (by positivity) (by norm_num))

end
end AggarwalHuang
