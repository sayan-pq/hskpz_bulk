module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoHiddenKernel
public import HalfSpaceKPZ.Probability.BrownianCompactTube
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The adapted reciprocal shift of the Brownian exponential functional -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- The Brownian exponential primitive, extended to real times by using
the path's value at zero for negative arguments. -/
@[expose] def matsumotoYorPrimitive (p : C(ℝ≥0,ℝ)) (t : ℝ) : ℝ :=
  ∫ s in 0..t, exp (2*p s.toNNReal)

theorem hasDerivAt_matsumotoYorPrimitive (p : C(ℝ≥0,ℝ)) (t : ℝ) :
    HasDerivAt (matsumotoYorPrimitive p) (exp (2*p t.toNNReal)) t := by
  have h : Continuous (fun s : ℝ ↦ exp (2*p s.toNNReal)) :=
    Real.continuous_exp.comp ((p.continuous.comp continuous_real_toNNReal).const_mul _)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem continuous_matsumotoYorPrimitive (p : C(ℝ≥0,ℝ)) :
    Continuous (matsumotoYorPrimitive p) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_matsumotoYorPrimitive p t).continuousAt

@[simp] theorem matsumotoYorPrimitive_zero (p : C(ℝ≥0,ℝ)) :
    matsumotoYorPrimitive p 0 = 0 := intervalIntegral.integral_same

theorem matsumotoYorPrimitive_nonneg (p : C(ℝ≥0,ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ matsumotoYorPrimitive p t :=
  intervalIntegral.integral_nonneg ht (fun _ _ ↦ exp_nonneg _)

theorem matsumotoYorPrimitive_pos (p : C(ℝ≥0,ℝ)) {t : ℝ} (ht : 0 < t) :
    0 < matsumotoYorPrimitive p t := by
  have h : Continuous (fun s : ℝ ↦ exp (2*p s.toNNReal)) :=
    Real.continuous_exp.comp ((p.continuous.comp continuous_real_toNNReal).const_mul _)
  exact intervalIntegral.integral_pos ht h.continuousOn
    (fun s _ ↦ exp_nonneg _) ⟨0,left_mem_Icc.mpr ht.le,exp_pos _⟩

/-- The visible log-gap and the positive reciprocal primitive. -/
@[expose] def matsumotoYorVisible (p : C(ℝ≥0,ℝ)) (t : ℝ≥0) : ℝ :=
  log (matsumotoYorPrimitive p t)-p t

@[expose] def matsumotoYorReciprocal (p : C(ℝ≥0,ℝ)) (t : ℝ≥0) : ℝ :=
  (matsumotoYorPrimitive p t)⁻¹

/-- An adapted transformation with a constant nonnegative reciprocal
shift. Its value at a time uses only the path up to that time. -/
@[expose] def matsumotoYorShift (c : ℝ) (hc : 0 ≤ c) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t ↦ p t-log (1+c*matsumotoYorPrimitive p t), by
    have h : Continuous (fun t : ℝ≥0 ↦ 1+c*matsumotoYorPrimitive p t) :=
      continuous_const.add (((continuous_matsumotoYorPrimitive p).comp NNReal.continuous_coe).const_mul c)
    exact p.continuous.sub (h.log (fun t ↦ (by
      have hA := matsumotoYorPrimitive_nonneg p t.coe_nonneg
      positivity : 0 < 1+c*matsumotoYorPrimitive p t).ne'))⟩

@[simp] theorem matsumotoYorShift_zero (c : ℝ) (hc : 0 ≤ c) (p : C(ℝ≥0,ℝ)) :
    matsumotoYorShift c hc p 0 = p 0 := by
  simp [matsumotoYorShift]

/-- The primitive after the adapted shift is the original primitive
divided by its shift denominator. -/
theorem matsumotoYorPrimitive_shift (c : ℝ) (hc : 0 ≤ c) (p : C(ℝ≥0,ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    matsumotoYorPrimitive (matsumotoYorShift c hc p) t =
      matsumotoYorPrimitive p t/(1+c*matsumotoYorPrimitive p t) := by
  let A := matsumotoYorPrimitive p
  let q (s : ℝ) := exp (2*p s.toNNReal)
  let D (s : ℝ) := 1+c*A s
  let F (s : ℝ) := A s/D s
  have hD (s : ℝ) (hs : 0 ≤ s) : 0 < D s := by
    have hA := matsumotoYorPrimitive_nonneg p hs
    unfold D A
    positivity
  have hDeriv (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt F (q s/(D s)^2) s := by
    have hs' : 0 ≤ s := ((uIcc_of_le ht ▸ hs) : s ∈ Icc 0 t).1
    have h1 : HasDerivAt A (q s) s := hasDerivAt_matsumotoYorPrimitive p s
    have h2 : HasDerivAt D (c*q s) s := (h1.const_mul c).const_add 1
    unfold F
    convert h1.div h2 (hD s hs').ne' using 1
    unfold D
    ring
  have hEq (s : ℝ) (hs : 0 ≤ s) :
      exp (2*matsumotoYorShift c hc p s.toNNReal) = q s/(D s)^2 := by
    change exp (2*(p s.toNNReal-log (1+c*A (s.toNNReal:ℝ)))) = _
    rw [Real.coe_toNNReal _ hs]
    change exp (2*(p s.toNNReal-log (D s))) = _
    rw [show 2*(p s.toNNReal-log (D s)) = 2*p s.toNNReal-(log (D s)+log (D s)) by ring,
      exp_sub,exp_add,exp_log (hD s hs),pow_two]
  have hC : ContinuousOn (fun s ↦ q s/(D s)^2) (uIcc 0 t) := by
    have hq : Continuous q :=
      Real.continuous_exp.comp ((p.continuous.comp continuous_real_toNNReal).const_mul _)
    have hd : Continuous D := continuous_const.add ((continuous_matsumotoYorPrimitive p).const_mul _)
    refine hq.continuousOn.div (hd.pow 2).continuousOn fun s hs ↦ pow_ne_zero _ (hD s ?_).ne'
    exact ((uIcc_of_le ht ▸ hs) : s ∈ Icc 0 t).1
  unfold matsumotoYorPrimitive at ⊢
  calc
    _ = ∫ s in 0..t, q s/(D s)^2 := intervalIntegral.integral_congr fun s hs ↦
      hEq s ((uIcc_of_le ht ▸ hs) : s ∈ Icc 0 t).1
    _ = F t-F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hC.intervalIntegrable
    _ = _ := by simp only [F,D,A,matsumotoYorPrimitive_zero,zero_div,sub_zero]; rfl

/-- The adapted shift preserves every strictly positive-time visible
coordinate, simultaneously on the complete observation window. -/
theorem matsumotoYorVisible_shift (c : ℝ) (hc : 0 ≤ c) (p : C(ℝ≥0,ℝ)) {t : ℝ≥0} (ht : 0 < t) :
    matsumotoYorVisible (matsumotoYorShift c hc p) t = matsumotoYorVisible p t := by
  have hA := matsumotoYorPrimitive_pos p (NNReal.coe_pos.mpr ht)
  have hD : 0 < 1+c*matsumotoYorPrimitive p t := by positivity
  unfold matsumotoYorVisible
  rw [matsumotoYorPrimitive_shift c hc p t.coe_nonneg,Real.log_div hA.ne' hD.ne']
  change log (matsumotoYorPrimitive p t)-log (1+c*matsumotoYorPrimitive p t)
    -(p t-log (1+c*matsumotoYorPrimitive p t)) = _
  ring

/-- The positive reciprocal terminal coordinate is translated by exactly
the shift parameter. -/
theorem matsumotoYorReciprocal_shift (c : ℝ) (hc : 0 ≤ c) (p : C(ℝ≥0,ℝ)) {t : ℝ≥0} (ht : 0 < t) :
    matsumotoYorReciprocal (matsumotoYorShift c hc p) t = matsumotoYorReciprocal p t+c := by
  have hA := matsumotoYorPrimitive_pos p (NNReal.coe_pos.mpr ht)
  unfold matsumotoYorReciprocal
  rw [matsumotoYorPrimitive_shift c hc p t.coe_nonneg,inv_div]
  field_simp [hA.ne']

/-- The hidden terminal driver is recovered from the visible terminal
height and the positive reciprocal. -/
theorem matsumotoYorHidden_eq_visible_reciprocal (p : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    p t = -matsumotoYorVisible p t-log (matsumotoYorReciprocal p t) := by
  unfold matsumotoYorVisible matsumotoYorReciprocal
  rw [log_inv]
  ring

/-- The primitive and both observable coordinates are measurable
functions of the driving continuous path. -/
theorem measurable_matsumotoYorPrimitive (t : ℝ≥0) :
    Measurable (fun p ↦ matsumotoYorPrimitive p t) := by
  simp only [matsumotoYorPrimitive,intervalIntegral.integral_of_le t.coe_nonneg]
  have m : Measurable (fun x : C(ℝ≥0,ℝ) × ℝ ↦ exp (2*x.1 x.2.toNNReal)) := by
    have h : Continuous (fun x : C(ℝ≥0,ℝ) × ℝ ↦ x.1 x.2.toNNReal) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
    exact (Real.continuous_exp.comp (h.const_mul _)).measurable
  exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (t:ℝ)))).measurable

theorem measurable_matsumotoYorVisible (t : ℝ≥0) : Measurable (fun p ↦ matsumotoYorVisible p t) :=
  (Real.measurable_log.comp (measurable_matsumotoYorPrimitive t)).sub (ContinuousMap.measurable_eval t)

theorem measurable_matsumotoYorReciprocal (t : ℝ≥0) :
    Measurable (fun p ↦ matsumotoYorReciprocal p t) :=
  (measurable_matsumotoYorPrimitive t).inv

theorem measurable_matsumotoYorShift (c : ℝ) (hc : 0 ≤ c) :
    Measurable (matsumotoYorShift c hc) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval t).sub
    (Real.measurable_log.comp ((measurable_matsumotoYorPrimitive t).const_mul c |>.const_add 1))

end HalfSpaceKPZ.Polymer
