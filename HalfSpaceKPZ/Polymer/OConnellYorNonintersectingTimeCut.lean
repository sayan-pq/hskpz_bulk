module

public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingPositivity
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Exact time cut for the finite multipath O'Connell–Yor polymer -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped Classical

namespace HalfSpaceKPZ.Polymer

private theorem hasDerivAt_oyNonintersectingJumpKernel {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s t : ℝ)
    (a b : OYParticleConfiguration m) :
    HasDerivAt (oyNonintersectingJumpKernel g s a b)
      (∑ j, if h : oyAllowedPredecessor b j then
        g (b.level j-1) t*oyNonintersectingJumpKernel g s a (oyPredecessor b j h) t else 0) t := by
  conv =>
    arg 1
    ext q
    rw [oyNonintersectingJumpKernel_eq_lastJump]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j _
  by_cases h : oyAllowedPredecessor b j
  · simp only [dite_eq_left h]
    have hC : Continuous (fun v ↦ g (b.level j-1) v*oyNonintersectingJumpKernel g s a (oyPredecessor b j h) v) :=
      (g (b.level j-1)).continuous.mul (continuous_oyNonintersectingJumpKernel g s a (oyPredecessor b j h))
    exact intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable s t)
      hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  · simp only [dite_eq_right h]
    exact hasDerivAt_const t 0

/-- The finite weighted cut identity for any finite set of configurations
containing the terminal configuration and closed under legal predecessors. -/
theorem oyNonintersectingJumpKernel_timeCut {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s u t : ℝ)
    (a b : OYParticleConfiguration m) (S : Finset (OYParticleConfiguration m))
    (hb : b ∈ S) (hS : ∀ c ∈ S, ∀ j h, oyPredecessor c j h ∈ S) :
    oyNonintersectingJumpKernel g s a b t =
      ∑ c ∈ S, oyNonintersectingJumpKernel g s a c u * oyNonintersectingJumpKernel g u c b t := by
  let K := oyNonintersectingJumpKernel (m := m) g
  let D (v : ℝ) := K s a b v - ∑ c ∈ S, K s a c u*K u c b v
  have hD (v : ℝ) : HasDerivAt D 0 v := by
    have hRight := HasDerivAt.fun_sum (u := S) fun c _ ↦
      (hasDerivAt_oyNonintersectingJumpKernel g u v c b).const_mul (K s a c u)
    have hDeriv := (hasDerivAt_oyNonintersectingJumpKernel g s v a b).sub hRight
    convert hDeriv using 1
    symm
    rw [sub_eq_zero]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : oyAllowedPredecessor b j
    · simp only [dite_eq_left hj]
      simp_rw [K,mul_left_comm (oyNonintersectingJumpKernel g s a _ u)]
      rw [← Finset.mul_sum,← oyNonintersectingJumpKernel_timeCut g s u v a (oyPredecessor b j hj) S
        (hS b hb j hj) hS]
    · simp [hj]
  have h0 : D u = 0 := by
    have hAt (c : OYParticleConfiguration m) : K u c b u = if c = b then 1 else 0 := by
      change oyNonintersectingJumpKernel g u c b u = _
      rw [oyNonintersectingJumpKernel_eq_lastJump]
      simp
    simp only [D,hAt,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',hb,ite_true,sub_self]
  have hEnd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ hD v) ((continuous_const : Continuous (fun _ : ℝ ↦ (0:ℝ))).intervalIntegrable u t)
  rw [intervalIntegral.integral_zero,h0,sub_zero] at hEnd
  exact sub_eq_zero.mp hEnd.symm
termination_by ∑ i, b.level i
decreasing_by exact sum_level_oyPredecessor_lt b j hj

/-- All strictly ordered configurations with levels from zero through L. -/
@[expose] def oyBoundedConfigurations (m L : ℕ) : Finset (OYParticleConfiguration m) :=
  ((univ : Finset (Fin m → Fin (L+1))).filter StrictMono).attach.image
    (fun c ↦ ⟨fun i ↦ (c.val i).val,Fin.val_strictMono.comp (mem_filter.mp c.property).2⟩)

theorem mem_oyBoundedConfigurations {m L : ℕ} {b : OYParticleConfiguration m} :
    b ∈ oyBoundedConfigurations m L ↔ ∀ j, b.level j ≤ L := by
  classical
  unfold oyBoundedConfigurations
  constructor
  · intro hb
    obtain ⟨c,_,rfl⟩ := mem_image.mp hb
    exact fun j ↦ Nat.le_of_lt_succ (c.val j).isLt
  · intro hb
    let c (i : Fin m) : Fin (L+1) := ⟨b.level i,Nat.lt_succ_of_le (hb i)⟩
    have hc : StrictMono c := b.strictMono
    let c' : {v // v ∈ (univ : Finset (Fin m → Fin (L+1))).filter StrictMono} :=
      ⟨c,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
    refine mem_image.mpr ⟨c',mem_attach _ _,?_⟩
    exact OYParticleConfiguration.ext rfl

theorem oyPredecessor_mem_oyBoundedConfigurations {m L : ℕ} {b : OYParticleConfiguration m}
    (hb : b ∈ oyBoundedConfigurations m L) (j : Fin m) (h : oyAllowedPredecessor b j) :
    oyPredecessor b j h ∈ oyBoundedConfigurations m L := by
  rw [mem_oyBoundedConfigurations] at hb ⊢
  exact fun i ↦ (oyPredecessorLevels_le b j i).trans (hb i)

end HalfSpaceKPZ.Polymer
