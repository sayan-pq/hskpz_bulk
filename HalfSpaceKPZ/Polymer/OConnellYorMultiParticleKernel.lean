module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! # Ordered multiparticle kernels for weighted O'Connell–Yor jumps -/

noncomputable section

public section

open Finset MeasureTheory
open scoped Classical

namespace HalfSpaceKPZ.Polymer

/-- Single-particle kernel for a path that jumps from level j to level j+1
at time q with weight g j q. Integration groups paths by their last jump. -/
@[expose] def oyWeightedJumpKernel (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (a : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => if a = 0 then 1 else 0
  | b+1, t => (if a = b+1 then 1 else 0) + ∫ q in s..t, g b q*oyWeightedJumpKernel g s a b q

theorem oyWeightedJumpKernel_sameTime (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (a b : ℕ) :
    oyWeightedJumpKernel g s a b s = if a = b then 1 else 0 := by
  cases b <;> simp [oyWeightedJumpKernel]

theorem oyWeightedJumpKernel_zero_of_lt (g : ℕ → C(ℝ,ℝ)) (s t : ℝ) {a b : ℕ} (h : b < a) :
    oyWeightedJumpKernel g s a b t = 0 := by
  induction b generalizing t with
  | zero => simp [oyWeightedJumpKernel,ne_of_gt h]
  | succ b ih =>
    simp only [oyWeightedJumpKernel,ne_of_gt h]
    simp [fun q ↦ ih q (lt_trans (Nat.lt_succ_self b) h)]

theorem continuous_oyWeightedJumpKernel (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (a b : ℕ) :
    Continuous (oyWeightedJumpKernel g s a b) := by
  induction b with
  | zero => exact continuous_const
  | succ b ih =>
    change Continuous (fun t : ℝ ↦ (if a = b+1 then (1:ℝ) else 0)+
      ∫ q in s..t, g b q*oyWeightedJumpKernel g s a b q)
    exact continuous_const.add
      (intervalIntegral.differentiable_integral_of_continuous ((g b).continuous.mul ih)).continuous

/-- Differentiating the terminal time inserts the last jump. -/
theorem hasDerivAt_oyWeightedJumpKernel (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (a b : ℕ) (t : ℝ) :
    HasDerivAt (oyWeightedJumpKernel g s a b)
      (if 0 < b then g (b-1) t*oyWeightedJumpKernel g s a (b-1) t else 0) t := by
  cases b with
  | zero =>
    simpa [oyWeightedJumpKernel] using (hasDerivAt_const t (if a = 0 then (1:ℝ) else 0))
  | succ b =>
    have hC : Continuous (fun q ↦ g b q*oyWeightedJumpKernel g s a b q) :=
      (g b).continuous.mul (continuous_oyWeightedJumpKernel g s a b)
    have hD := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable s t)
      hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
    simpa only [oyWeightedJumpKernel, Nat.zero_lt_succ, ite_eq_left, Nat.add_sub_cancel] using
      hD.const_add (if a = b+1 then (1:ℝ) else 0)

/-- Strictly ordered particle levels. -/
@[ext] structure OYParticleConfiguration (m : ℕ) where
  level : Fin m → ℕ
  strictMono : StrictMono level

/-- Reversing the terminal jump at position j decreases that terminal level
by one. -/
@[expose] def oyPredecessorLevels {m : ℕ} (b : OYParticleConfiguration m) (j : Fin m) : Fin m → ℕ :=
  Function.update b.level j (b.level j-1)

theorem monotone_oyPredecessorLevels {m : ℕ} (b : OYParticleConfiguration m) (j : Fin m) :
    Monotone (oyPredecessorLevels b j) := by
  intro i l hil
  rcases hil.eq_or_lt with rfl | hil
  · exact le_rfl
  unfold oyPredecessorLevels
  by_cases hli : i = j
  · subst i
    rw [Function.update_self,Function.update_of_ne hil.ne']
    exact (Nat.sub_le _ _).trans (b.strictMono hil).le
  · rw [Function.update_of_ne hli]
    by_cases hlj : l = j
    · subst l
      rw [Function.update_self]
      exact Nat.le_sub_one_of_lt (b.strictMono hil)
    · rw [Function.update_of_ne hlj]
      exact (b.strictMono hil).le

/-- A last jump can be reversed precisely when the moving particle has
positive level and the preceding configuration is still strictly ordered. -/
@[expose] def oyAllowedPredecessor {m : ℕ} (b : OYParticleConfiguration m) (j : Fin m) : Prop :=
  0 < b.level j ∧ StrictMono (oyPredecessorLevels b j)

/-- The strictly ordered predecessor at an allowable last jump. -/
@[expose] def oyPredecessor {m : ℕ} (b : OYParticleConfiguration m) (j : Fin m)
    (h : oyAllowedPredecessor b j) : OYParticleConfiguration m :=
  ⟨oyPredecessorLevels b j,h.2⟩

/-- An allowable reverse jump decreases the sum of the particle levels. -/
theorem sum_level_oyPredecessor_lt {m : ℕ} (b : OYParticleConfiguration m) (j : Fin m)
    (h : oyAllowedPredecessor b j) : ∑ i, (oyPredecessor b j h).level i < ∑ i, b.level i := by
  have he : (∑ i ∈ Finset.univ.erase j, (oyPredecessor b j h).level i) =
      ∑ i ∈ Finset.univ.erase j, b.level i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),← Finset.sum_erase_add _ _ (Finset.mem_univ j),he]
  change (∑ i ∈ Finset.univ.erase j, b.level i)+oyPredecessorLevels b j j <
    (∑ i ∈ Finset.univ.erase j, b.level i)+b.level j
  rw [oyPredecessorLevels,Function.update_self]
  exact Nat.add_lt_add_left (Nat.sub_lt h.1 Nat.one_pos) _

/-- The weighted multipath partition. It sums only last jumps from valid
strictly ordered configurations, with no contribution from colliding paths. -/
@[expose] def oyNonintersectingJumpKernel {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s : ℝ)
    (a b : OYParticleConfiguration m) (t : ℝ) : ℝ :=
  (if a = b then 1 else 0) + ∑ j : Fin m,
    if h : oyAllowedPredecessor b j then
      ∫ q in s..t, g (b.level j-1) q*oyNonintersectingJumpKernel g s a (oyPredecessor b j h) q
    else 0
termination_by ∑ i, b.level i
decreasing_by exact sum_level_oyPredecessor_lt b j h

/-- The exact last-jump recursion for the weighted nonintersecting kernel. -/
theorem oyNonintersectingJumpKernel_eq_lastJump {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s t : ℝ)
    (a b : OYParticleConfiguration m) :
    oyNonintersectingJumpKernel g s a b t =
      (if a = b then 1 else 0) + ∑ j : Fin m,
        if h : oyAllowedPredecessor b j then
          ∫ q in s..t, g (b.level j-1) q*oyNonintersectingJumpKernel g s a (oyPredecessor b j h) q
        else 0 := by
  rw [oyNonintersectingJumpKernel]

end HalfSpaceKPZ.Polymer
