module

public import HalfSpaceKPZ.Polymer.OConnellYorLineGauge
import Mathlib.Data.Finset.Max

/-! # Support and positivity of the nonintersecting O'Connell–Yor partition -/

noncomputable section

public section

open Finset MeasureTheory Real Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

theorem oyPredecessorLevels_le {m : ℕ} (b : OYParticleConfiguration m) (j i : Fin m) :
    oyPredecessorLevels b j i ≤ b.level i := by
  by_cases hi : i = j
  · subst i
    simp only [oyPredecessorLevels,Function.update_self]
    exact Nat.sub_le _ _
  · rw [oyPredecessorLevels,Function.update_of_ne hi]

/-- The terminal-time dependence of the nonintersecting partition is continuous. -/
theorem continuous_oyNonintersectingJumpKernel {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s : ℝ)
    (a b : OYParticleConfiguration m) :
    Continuous (oyNonintersectingJumpKernel g s a b) := by
  have he : oyNonintersectingJumpKernel g s a b = fun t ↦
      (Matrix.of fun i j ↦ oyWeightedJumpKernel g s (a.level i) (b.level j) t).det := by
    funext t
    exact (det_oyWeightedJumpKernel_eq_nonintersecting g s a b t).symm
  rw [he]
  exact (continuous_matrix (fun i j ↦ continuous_oyWeightedJumpKernel g s (a.level i) (b.level j))).matrix_det

/-- Pure-birth paths cannot reach backwards in any ordered particle level. -/
theorem oyNonintersectingJumpKernel_eq_zero_of_not_le {m : ℕ} (g : ℕ → C(ℝ,ℝ))
    (s t : ℝ) (a b : OYParticleConfiguration m) (hbad : ¬ ∀ i, a.level i ≤ b.level i) :
    oyNonintersectingJumpKernel g s a b t = 0 := by
  have hab : a ≠ b := fun h ↦ hbad (fun i ↦ h ▸ le_rfl)
  rw [oyNonintersectingJumpKernel_eq_lastJump,ite_eq_right hab,zero_add]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : oyAllowedPredecessor b j
  · rw [dite_eq_left h]
    have hbad' : ¬ ∀ i, a.level i ≤ (oyPredecessor b j h).level i :=
      fun h' ↦ hbad (fun i ↦ (h' i).trans (oyPredecessorLevels_le b j i))
    conv =>
      lhs
      congr
      ext q
      rw [oyNonintersectingJumpKernel_eq_zero_of_not_le g s q a (oyPredecessor b j h) hbad',mul_zero]
    exact intervalIntegral.integral_zero
  · rw [dite_eq_right h]
termination_by ∑ i, b.level i
decreasing_by exact sum_level_oyPredecessor_lt b j h

/-- With nonnegative jump weights, every nonintersecting partition is nonnegative. -/
theorem oyNonintersectingJumpKernel_nonneg {m : ℕ} (g : ℕ → C(ℝ,ℝ))
    (hg : ∀ j q, 0 ≤ g j q) {s t : ℝ} (hst : s ≤ t) (a b : OYParticleConfiguration m) :
    0 ≤ oyNonintersectingJumpKernel g s a b t := by
  rw [oyNonintersectingJumpKernel_eq_lastJump]
  apply add_nonneg
  · split <;> positivity
  · apply Finset.sum_nonneg
    intro j _
    by_cases h : oyAllowedPredecessor b j
    · rw [dite_eq_left h]
      exact intervalIntegral.integral_nonneg hst fun q hq ↦ mul_nonneg (hg _ _)
        (oyNonintersectingJumpKernel_nonneg g hg hq.1 a (oyPredecessor b j h))
    · rw [dite_eq_right h]
termination_by ∑ i, b.level i
decreasing_by exact sum_level_oyPredecessor_lt b j h

private theorem exists_oyAllowedPredecessor_of_ne {m : ℕ} (a b : OYParticleConfiguration m)
    (hab : ∀ i, a.level i ≤ b.level i) (hne : a ≠ b) :
    ∃ j, ∃ h : oyAllowedPredecessor b j, ∀ i, a.level i ≤ (oyPredecessor b j h).level i := by
  let J := univ.filter (fun j ↦ a.level j < b.level j)
  have hJ : J.Nonempty := by
    by_contra hn
    apply hne
    apply OYParticleConfiguration.ext
    funext i
    exact le_antisymm (hab i) (le_of_not_gt (fun hi ↦ hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))
  let j := J.min' hJ
  have hj : a.level j < b.level j := (mem_filter.mp (min'_mem J hJ)).2
  have hBefore (i : Fin m) (hi : i < j) : b.level i = a.level i := by
    apply le_antisymm _ (hab i)
    exact le_of_not_gt (fun hlt ↦ (not_le_of_gt hi) (min'_le J i (mem_filter.mpr ⟨mem_univ _,hlt⟩)))
  have hAllow : oyAllowedPredecessor b j := by
    refine ⟨(Nat.zero_le _).trans_lt hj,?_⟩
    intro i l hil
    by_cases hi : i = j
    · subst i
      rw [oyPredecessorLevels,Function.update_self,Function.update_of_ne hil.ne']
      exact (Nat.sub_le _ _).trans_lt (b.strictMono hil)
    · by_cases hl : l = j
      · subst l
        rw [oyPredecessorLevels,Function.update_of_ne hi,Function.update_self,hBefore i hil]
        exact (a.strictMono hil).trans_le (Nat.le_sub_one_of_lt hj)
      · simp only [oyPredecessorLevels,Function.update_of_ne hi,Function.update_of_ne hl]
        exact b.strictMono hil
  refine ⟨j,hAllow,fun i ↦ ?_⟩
  change a.level i ≤ oyPredecessorLevels b j i
  by_cases hi : i = j
  · subst i
    simpa only [oyPredecessorLevels,Function.update_self] using Nat.le_sub_one_of_lt hj
  · simpa only [oyPredecessorLevels,Function.update_of_ne hi] using hab i

/-- With strictly positive jump weights and positive time, the partition is
positive exactly on coordinatewise ordered start and end configurations. -/
theorem oyNonintersectingJumpKernel_pos_iff {m : ℕ} (g : ℕ → C(ℝ,ℝ))
    (hg : ∀ j q, 0 < g j q) {s t : ℝ} (hst : s < t) (a b : OYParticleConfiguration m) :
    0 < oyNonintersectingJumpKernel g s a b t ↔ ∀ i, a.level i ≤ b.level i := by
  constructor
  · intro h h'
    by_contra hb
    have hz := oyNonintersectingJumpKernel_eq_zero_of_not_le g s t a b (fun hab ↦ hb (hab h'))
    exact h.ne' hz
  · intro hab
    rw [oyNonintersectingJumpKernel_eq_lastJump]
    let A (j : Fin m) := if h : oyAllowedPredecessor b j then
      ∫ q in s..t, g (b.level j-1) q*oyNonintersectingJumpKernel g s a (oyPredecessor b j h) q else 0
    change 0 < (if a = b then 1 else 0) + ∑ j, A j
    have hNonneg (j : Fin m) : 0 ≤ A j := by
      by_cases h : oyAllowedPredecessor b j
      · simp only [A,dite_eq_left h]
        exact intervalIntegral.integral_nonneg hst.le fun q hq ↦ mul_nonneg (hg _ _).le
          (oyNonintersectingJumpKernel_nonneg g (fun k v ↦ (hg k v).le) hq.1 a (oyPredecessor b j h))
      · simp only [A,dite_eq_right h,le_refl]
    by_cases he : a = b
    · rw [ite_eq_left he]
      exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ ↦ hNonneg j)
    · rw [ite_eq_right he,zero_add]
      obtain ⟨j,hj,hab'⟩ := exists_oyAllowedPredecessor_of_ne a b hab he
      refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ ↦ hNonneg i) (mem_univ j))
      simp only [A,dite_eq_left hj,intervalIntegral.integral_of_le hst.le,← restrict_Ioo_eq_restrict_Ioc]
      let Q (q : ℝ) := g (b.level j-1) q*oyNonintersectingJumpKernel g s a (oyPredecessor b j hj) q
      change 0 < ∫ q in Ioo s t, Q q
      have hQ : ∀ q ∈ Ioo s t, 0 < Q q := fun q hq ↦ mul_pos (hg _ _)
        ((oyNonintersectingJumpKernel_pos_iff g hg hq.1 a (oyPredecessor b j hj)).2 hab')
      have hC : Continuous Q := (g (b.level j-1)).continuous.mul
        (continuous_oyNonintersectingJumpKernel g s a (oyPredecessor b j hj))
      have hI : IntegrableOn Q (Ioo s t) :=
        (hC.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hNN : 0 ≤ᵐ[volume.restrict (Ioo s t)] Q :=
        (ae_restrict_mem measurableSet_Ioo).mono (fun q hq ↦ (hQ q hq).le)
      rw [setIntegral_pos_iff_support_of_nonneg_ae hNN hI]
      have hSet : Q.support ∩ Ioo s t = Ioo s t :=
        inter_eq_right.mpr (fun q hq ↦ (hQ q hq).ne')
      rw [hSet]
      simp [hst]
termination_by ∑ i, b.level i
decreasing_by exact sum_level_oyPredecessor_lt b j hj

theorem oyNonintersectingLinePartition_pos_iff {m : ℕ} (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (L : ℕ)
    (a b : OYParticleConfiguration m) {s t : ℝ} (hst : s < t) :
    0 < oyNonintersectingLinePartition β f L a b s t ↔ ∀ i, a.level i ≤ b.level i := by
  have h₀ : 0 < ∏ i, exp (-β*f (L-a.level i) s) := Finset.prod_pos (fun _ _ ↦ Real.exp_pos _)
  have h₁ : 0 < ∏ i, exp (β*f (L-b.level i) t) := Finset.prod_pos (fun _ _ ↦ Real.exp_pos _)
  have hg (j : ℕ) (q : ℝ) : 0 < oyLineJumpWeight β f L j q := Real.exp_pos _
  rw [oyNonintersectingLinePartition,mul_pos_iff_of_pos_right h₁,mul_pos_iff_of_pos_left h₀]
  exact oyNonintersectingJumpKernel_pos_iff (oyLineJumpWeight β f L) hg hst a b

end HalfSpaceKPZ.Polymer
