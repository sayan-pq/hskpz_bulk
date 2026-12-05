module

public import HalfSpaceKPZ.Polymer.OConnellYorDysonEndpointRecursion
public import HalfSpaceKPZ.Polymer.OConnellYorDysonOccupation
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The Dyson jump lottery and the exact continuous-time transition -/

noncomputable section

public section

open Finset Function MeasureTheory ProbabilityTheory Real
open scoped Classical NNReal Interval

namespace HalfSpaceKPZ.Polymer

private def oyDysonDurationPower (r s t : ℝ) (n : ℕ) : ℝ :=
  (r*(t-s))^n/(n.factorial:ℝ)

private theorem integral_oyDysonDurationPower (r s t : ℝ) (n : ℕ) :
    (∫ q in s..t, r*oyDysonDurationPower r s q n) = oyDysonDurationPower r s t (n+1) := by
  have hD (q : ℝ) : HasDerivAt (fun v ↦ oyDysonDurationPower r s v (n+1))
      (r*oyDysonDurationPower r s q n) q := by
    unfold oyDysonDurationPower
    convert ((((hasDerivAt_id q).sub_const s).const_mul r).pow (n+1)).div_const
      ((n+1).factorial:ℝ) using 1
    · rfl
    · simp only [id_eq,Nat.add_sub_cancel,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      have h₁ : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h₂ : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp [h₁,h₂]
  have hCont : Continuous (fun q : ℝ ↦ r*oyDysonDurationPower r s q n) := by
    unfold oyDysonDurationPower
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hD q) (hCont.intervalIntegrable s t)]
  simp [oyDysonDurationPower]

private theorem oyNonintersectingJumpKernel_eq_dysonSkeletonMass {m : ℕ} (hm : 0 < m)
    (r s t : ℝ) (a b : OYParticleConfiguration m) :
    oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ r) s a b t =
      if (∑ i, a.level i) ≤ ∑ i, b.level i then
        oyDysonSkeletonMass ((∑ i, b.level i)-(∑ i, a.level i)) a b *
          (oyParticleVandermonde a/oyParticleVandermonde b) *
          oyDysonDurationPower ((m:ℝ)*r) s t ((∑ i, b.level i)-(∑ i, a.level i))
      else 0 := by
  let A := ∑ i, a.level i
  let B := ∑ i, b.level i
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [oyNonintersectingJumpKernel_eq_lastJump]
  change _ = if A ≤ B then _ else 0
  by_cases hlt : A < B
  · have hne : a ≠ b := fun he ↦ (hlt.ne (by simp [A,B,he]))
    obtain ⟨n,hn⟩ : ∃ n, B-A = n+1 := ⟨B-A-1,by omega⟩
    rw [ite_eq_right hne, zero_add, ite_eq_left hlt.le]
    change _ = oyDysonSkeletonMass (B-A) a b * _ * oyDysonDurationPower _ _ _ (B-A)
    rw [hn,oyDysonSkeletonMass_succ,sum_mul,sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases hi : oyAllowedPredecessor b i
    · simp only [dite_eq_left hi]
      let c := oyPredecessor b i hi
      have hc := sum_level_oyDysonPredecessor_add_one b i hi
      change (∑ j,c.level j)+1 = B at hc
      have hAC : A ≤ ∑ j,c.level j := by omega
      have hN : (∑ j,c.level j)-A = n := by omega
      have hRec (q : ℝ) :
          oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ r) s a c q =
            oyDysonSkeletonMass n a c * (oyParticleVandermonde a/oyParticleVandermonde c) *
              oyDysonDurationPower ((m:ℝ)*r) s q n := by
        rw [oyNonintersectingJumpKernel_eq_dysonSkeletonMass hm r s q a c]
        change (if A ≤ ∑ j,c.level j then oyDysonSkeletonMass ((∑ j,c.level j)-A) a c * _ *
          oyDysonDurationPower _ _ _ ((∑ j,c.level j)-A) else 0) = _
        rw [ite_eq_left hAC,hN]
      change (∫ q in s..t, r*oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ r) s a c q) = _
      simp only [hRec]
      have hScale : (∫ q in s..t, r*(oyDysonSkeletonMass n a c *
          (oyParticleVandermonde a/oyParticleVandermonde c)*oyDysonDurationPower ((m:ℝ)*r) s q n)) =
        (oyDysonSkeletonMass n a c*(oyParticleVandermonde a/oyParticleVandermonde c)/(m:ℝ))*
          ∫ q in s..t, ((m:ℝ)*r)*oyDysonDurationPower ((m:ℝ)*r) s q n := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro q _
        field_simp [hm'.ne']
      change (∫ q in s..t, r*(oyDysonSkeletonMass n a c *
          (oyParticleVandermonde a/oyParticleVandermonde c)*oyDysonDurationPower ((m:ℝ)*r) s q n)) =
        oyParticleVandermonde b / ((m:ℝ)*oyParticleVandermonde c) * oyDysonSkeletonMass n a c *
          (oyParticleVandermonde a/oyParticleVandermonde b) * oyDysonDurationPower ((m:ℝ)*r) s t (n+1)
      rw [hScale,integral_oyDysonDurationPower]
      field_simp [(oyParticleVandermonde_pos b).ne', (oyParticleVandermonde_pos c).ne', hm'.ne']
    · simp [hi]
  · have hBA : B ≤ A := le_of_not_gt hlt
    have hZero : (∑ i : Fin m, if h : oyAllowedPredecessor b i then
          ∫ q in s..t, (ContinuousMap.const ℝ r) q*
            oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ r) s a (oyPredecessor b i h) q
          else 0) = 0 := by
      apply sum_eq_zero
      intro i _
      split
      · rename_i hi
        let c := oyPredecessor b i hi
        have hc := sum_level_oyDysonPredecessor_add_one b i hi
        change (∑ j,c.level j)+1 = B at hc
        have hAC : ¬ A ≤ ∑ j,c.level j := by omega
        have hRec (q : ℝ) :
            oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ r) s a c q = 0 := by
          rw [oyNonintersectingJumpKernel_eq_dysonSkeletonMass hm r s q a c]
          change (if A ≤ ∑ j,c.level j then _ else 0) = 0
          rw [ite_eq_right hAC]
        change (∫ q in s..t, r*oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ r) s a c q) = 0
        simp only [hRec,mul_zero,intervalIntegral.integral_zero]
      · rfl
    rw [hZero,add_zero]
    by_cases hEq : A = B
    · rw [ite_eq_left hEq.le]
      change _ = oyDysonSkeletonMass (B-A) a b * _ * oyDysonDurationPower _ _ _ (B-A)
      rw [Nat.sub_eq_zero_of_le hBA,oyDysonSkeletonMass_zero,oyDysonDirac_apply]
      by_cases he : a = b
      · subst b
        simp [oyDysonDurationPower,(oyParticleVandermonde_pos a).ne']
      · simp [he]
    · have hne : a ≠ b := fun he ↦ hEq (by simp [A,B,he])
      rw [ite_eq_right hne, ite_eq_right (by omega : ¬ A ≤ B)]
termination_by ∑ i, b.level i
decreasing_by all_goals exact sum_level_oyPredecessor_lt _ _ ‹_›

/-- The Poissonized normalized jump chain is exactly the killed Poisson
transition multiplied by the Vandermonde endpoint ratio. -/
theorem oyPoissonDysonTransition_eq_poissonized {m : ℕ} (hm : 0 < m)
    (rate : ℝ≥0) {d : ℝ} (hd : 0 ≤ d) (a b : OYParticleConfiguration m) :
    oyPoissonDysonTransition rate d a b =
      oyPoissonizedDyson ((m:ℝ≥0)*rate*d.toNNReal) (oyDysonDirac b) a := by
  have hJ := oyPoissonNonintersectingTransition_eq_jumpKernel rate hd a b
  rw [sub_zero] at hJ
  rw [oyPoissonDysonTransition, hJ, oyNonintersectingJumpKernel_eq_dysonSkeletonMass hm]
  unfold oyPoissonizedDyson
  let A := ∑ i, a.level i
  let B := ∑ i, b.level i
  let n := B-A
  change _ * (if A ≤ B then oyDysonSkeletonMass n a b * _ *
    oyDysonDurationPower _ 0 d n else 0) * _ =
    ∑' j : ℕ, (poissonMeasure _).real {j} * oyDysonSkeletonMass j a b
  by_cases hAB : A ≤ B
  · rw [ite_eq_left hAB, tsum_eq_single n]
    · rw [poissonMeasure_real_singleton]
      simp only [NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ hd,oyDysonDurationPower,sub_zero]
      have he : -(m:ℝ)*((rate:ℝ)*d) = -((m:ℝ)*(rate:ℝ)*d) := by ring
      rw [he]
      field_simp [(oyParticleVandermonde_pos a).ne', (oyParticleVandermonde_pos b).ne']
    · intro j hj
      rw [oyDysonSkeletonMass_eq_zero_of_sum_ne j a b (by change A+j ≠ B; omega),mul_zero]
  · have h (j : ℕ) : oyDysonSkeletonMass j a b = 0 :=
      oyDysonSkeletonMass_eq_zero_of_sum_ne j a b (by change A+j ≠ B; omega)
    simp [h,hAB]

end HalfSpaceKPZ.Polymer
