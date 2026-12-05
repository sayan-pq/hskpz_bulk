module

public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingTimeCut
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonIncrement

/-! # The killed nonintersecting Poisson transition kernel -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem oyWeightedJumpKernel_const_at_add (rate : ℝ) (s t : ℝ) (a k : ℕ) :
    oyWeightedJumpKernel (fun _ ↦ ContinuousMap.const ℝ rate) s a (a+k) t =
      (rate*(t-s))^k/(k.factorial:ℝ) := by
  induction k generalizing t with
  | zero =>
    rw [Nat.add_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    cases a with
    | zero => simp [oyWeightedJumpKernel]
    | succ a =>
      simp only [oyWeightedJumpKernel,ite_true,
        oyWeightedJumpKernel_zero_of_lt _ _ _ (Nat.lt_succ_self a),mul_zero,intervalIntegral.integral_zero,add_zero]
  | succ k ih =>
    rw [show a+(k+1) = Nat.succ (a+k) by omega,oyWeightedJumpKernel,
      ite_eq_right (show a ≠ (a+k)+1 by omega),zero_add]
    simp_rw [ih,ContinuousMap.const_apply]
    let F (q : ℝ) := (rate*(q-s))^(k+1)/((k+1).factorial:ℝ)
    have hD (q : ℝ) : HasDerivAt F (rate*((rate*(q-s))^k/(k.factorial:ℝ))) q := by
      have h := (((hasDerivAt_id q).sub_const s).const_mul rate).pow (k+1)
      convert h.div_const ((k+1).factorial:ℝ) using 1
      · funext v
        simp [F,Pi.pow_apply]
      · simp only [id_eq,Nat.add_sub_cancel,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        have h₁ : (k.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h₂ : (k:ℝ)+1 ≠ 0 := by positivity
        field_simp [h₁,h₂]
    have hC : Continuous (fun q : ℝ ↦ rate*((rate*(q-s))^k/(k.factorial:ℝ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hD q) (hC.intervalIntegrable s t)]
    simp [F]

private theorem oyPoissonAtom_eq_weightedJumpKernel (rate : ℝ≥0) {s t : ℝ} (hst : s ≤ t)
    (a b : ℕ) :
    oyPoissonAtom (((rate:ℝ)*(t-s)).toNNReal) ((b:ℤ)-(a:ℤ)) =
      exp (-((rate:ℝ)*(t-s))) * oyWeightedJumpKernel (fun _ ↦ ContinuousMap.const ℝ (rate:ℝ)) s a b t := by
  by_cases hab : a ≤ b
  · have hK := oyWeightedJumpKernel_const_at_add (rate:ℝ) s t a (b-a)
    rw [Nat.add_sub_of_le hab] at hK
    rw [← Int.natCast_sub hab,oyPoissonAtom_natCast,poissonMeasure_real_singleton]
    have hNN : 0 ≤ (rate:ℝ)*(t-s) := mul_nonneg rate.property (sub_nonneg.mpr hst)
    simp only [Real.coe_toNNReal _ hNN,hK]
    ring
  · rw [oyWeightedJumpKernel_zero_of_lt _ _ _ (lt_of_not_ge hab),mul_zero,
      oyPoissonAtom,ite_eq_right (by omega)]

/-- The determinantal transition of m independent Poisson counters killed when two
ordered levels meet. -/
@[expose] def oyPoissonNonintersectingTransition {m : ℕ} (rate : ℝ≥0) (d : ℝ)
    (a b : OYParticleConfiguration m) : ℝ :=
  (Matrix.of fun i j ↦ oyPoissonAtom (((rate:ℝ)*d).toNNReal) ((b.level j:ℤ)-(a.level i:ℤ))).det

/-- The killed Poisson transition differs from the weighted last-jump
partition by the product of the m independent Poisson exponential factors. -/
theorem oyPoissonNonintersectingTransition_eq_jumpKernel {m : ℕ}
    (rate : ℝ≥0) {s t : ℝ} (hst : s ≤ t) (a b : OYParticleConfiguration m) :
    oyPoissonNonintersectingTransition rate (t-s) a b =
      exp (-(m:ℝ)*((rate:ℝ)*(t-s)))*
        oyNonintersectingJumpKernel (fun _ ↦ ContinuousMap.const ℝ (rate:ℝ)) s a b t := by
  let K := Matrix.of fun i j ↦ oyWeightedJumpKernel (fun _ ↦ ContinuousMap.const ℝ (rate:ℝ)) s (a.level i) (b.level j) t
  have hMat : (Matrix.of fun i j ↦ oyPoissonAtom (((rate:ℝ)*(t-s)).toNNReal) ((b.level j:ℤ)-(a.level i:ℤ))) =
      exp (-((rate:ℝ)*(t-s))) • K := by
    ext i j
    exact oyPoissonAtom_eq_weightedJumpKernel rate hst (a.level i) (b.level j)
  rw [oyPoissonNonintersectingTransition,hMat,Matrix.det_smul,Fintype.card_fin,← exp_natCast_mul,
    show K.det = _ from det_oyWeightedJumpKernel_eq_nonintersecting _ s a b t]
  congr 2
  ring

/-- The killed Poisson transition obeys the exact composition law on ordered levels. -/
theorem oyPoissonNonintersectingTransition_timeCut {m : ℕ} (rate : ℝ≥0)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (a b : OYParticleConfiguration m)
    (S : Finset (OYParticleConfiguration m)) (hb : b ∈ S)
    (hS : ∀ c ∈ S, ∀ j h, oyPredecessor c j h ∈ S) :
    oyPoissonNonintersectingTransition rate (t-s) a b =
      ∑ c ∈ S, oyPoissonNonintersectingTransition rate (u-s) a c *
        oyPoissonNonintersectingTransition rate (t-u) c b := by
  simp only [oyPoissonNonintersectingTransition_eq_jumpKernel rate (hsu.trans hut),
    oyPoissonNonintersectingTransition_eq_jumpKernel rate hsu,oyPoissonNonintersectingTransition_eq_jumpKernel rate hut]
  rw [oyNonintersectingJumpKernel_timeCut _ s u t a b S hb hS,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [show -(m:ℝ)*((rate:ℝ)*(t-s)) = -(m:ℝ)*((rate:ℝ)*(u-s))+(-(m:ℝ)*((rate:ℝ)*(t-u))) by ring,exp_add]
  ring

theorem oyPoissonNonintersectingTransition_nonneg {m : ℕ}
    (rate : ℝ≥0) {s t : ℝ} (hst : s ≤ t) (a b : OYParticleConfiguration m) :
    0 ≤ oyPoissonNonintersectingTransition rate (t-s) a b := by
  rw [oyPoissonNonintersectingTransition_eq_jumpKernel rate hst]
  exact mul_nonneg (exp_pos _).le (oyNonintersectingJumpKernel_nonneg _ (fun _ _ ↦ rate.property) hst a b)

theorem oyPoissonNonintersectingTransition_pos_iff {m : ℕ}
    {rate : ℝ≥0} (hrate : 0 < rate) {s t : ℝ} (hst : s < t) (a b : OYParticleConfiguration m) :
    0 < oyPoissonNonintersectingTransition rate (t-s) a b ↔ ∀ j, a.level j ≤ b.level j := by
  rw [oyPoissonNonintersectingTransition_eq_jumpKernel rate hst.le,mul_pos_iff_of_pos_left (exp_pos _)]
  exact oyNonintersectingJumpKernel_pos_iff _ (fun _ _ ↦ by exact_mod_cast hrate) hst a b


/-- The mass of an ordered intermediate configuration in the pinned Poisson
bridge. The denominator is its killed transition between the two pins. -/
@[expose] def oyPoissonNonintersectingBridgeCutMass {m : ℕ} (rate : ℝ≥0) (v d : ℝ)
    (a b c : OYParticleConfiguration m) : ℝ :=
  oyPoissonNonintersectingTransition rate v a c *
    oyPoissonNonintersectingTransition rate (d-v) c b /
    oyPoissonNonintersectingTransition rate d a b

theorem sum_oyPoissonNonintersectingBridgeCutMass {m L : ℕ} {rate : ℝ≥0}
    (hRate : 0 < rate) {v d : ℝ} (hv : 0 ≤ v) (hvd : v ≤ d) (hd : 0 < d)
    (a b : OYParticleConfiguration m) (hL : ∀ j, b.level j ≤ L) (hab : ∀ j, a.level j ≤ b.level j) :
    (∑ c ∈ oyBoundedConfigurations m L, oyPoissonNonintersectingBridgeCutMass rate v d a b c) = 1 := by
  have hPos : 0 < oyPoissonNonintersectingTransition rate d a b := by
    simpa only [sub_zero] using (oyPoissonNonintersectingTransition_pos_iff hRate hd a b).mpr hab
  have hCut := oyPoissonNonintersectingTransition_timeCut rate hv hvd a b (oyBoundedConfigurations m L)
    (mem_oyBoundedConfigurations.mpr hL) (fun _ hc ↦ oyPredecessor_mem_oyBoundedConfigurations hc)
  simp only [sub_zero] at hCut
  simp only [oyPoissonNonintersectingBridgeCutMass,← Finset.sum_div,hCut.symm,div_self hPos.ne']

end HalfSpaceKPZ.Polymer
