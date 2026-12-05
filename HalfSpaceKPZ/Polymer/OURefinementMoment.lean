module

public import HalfSpaceKPZ.Polymer.OUNoncollidingLocalMoment

/-! # The local noncolliding OU moment on a refining uniform time grid -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The Gaussian fourth-moment coefficient used in the local time estimate. -/
@[expose] def ouLocalMomentConstant : ℝ := 4*((∫ z : ℝ, z^4 ∂gaussianReal 0 1)+1)

theorem ouLocalMomentConstant_nonneg : 0 ≤ ouLocalMomentConstant := by
  have h : 0 ≤ ∫ z : ℝ, z^4 ∂gaussianReal 0 1 := integral_nonneg (fun _ ↦ by positivity)
  unfold ouLocalMomentConstant
  positivity

/-- The one-step coefficient for the absolute moment of order `2*p`. -/
@[expose] def ouLocalAbsMomentConstant (p : ℕ) : ℝ :=
  2^p*((∫ z : ℝ, |z|^(2*p) ∂gaussianReal 0 1)+1)

theorem ouLocalAbsMomentConstant_nonneg (p : ℕ) : 0 ≤ ouLocalAbsMomentConstant p := by
  have h : 0 ≤ ∫ z : ℝ, |z|^(2*p) ∂gaussianReal 0 1 := integral_nonneg (fun _ ↦ by positivity)
  unfold ouLocalAbsMomentConstant
  positivity

/-- For sufficiently fine uniform refinements, the one-step absolute moment of order `2*p`
of a coordinate observable is at most a universal multiple of the squared time step. -/
theorem eventually_noncollidingOUChain_observable_refinement_absMoment {n : ℕ}
    (F : OUCoordinateObservable n) {p : ℕ} (hp₀ : p ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ m : ℕ in atTop,
      ∀ r : ℕ → Ioo (0:ℝ) 1, (r 0:ℝ) = exp (-(T/((m:ℝ)+1))) →
      Integrable (fun ω ↦ |F.observe (ω 0)-F.observe (ω 1)|^(2*p))
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, |F.observe (ω 0)-F.observe (ω 1)|^(2*p)
        ∂noncollidingOUChain (n+1) r) ≤ ouLocalAbsMomentConstant p * (T/((m:ℝ)+1))^p := by
  let τ (m : ℕ) := T/((m:ℝ)+1)
  let R (m : ℕ) := exp (-(τ m))
  let d (m : ℕ) := √((1-R m)/(1+R m))
  have tτ : Tendsto τ atTop (𝓝 0) := by
    have he : (fun m : ℕ ↦ T*(1/((m:ℝ)+1))) = τ := by
      funext m
      exact (div_eq_mul_one_div T _).symm
    rw [← he]
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  have hτ (m : ℕ) : 0 < τ m := by unfold τ; positivity
  have tR : Tendsto R atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ fun m ↦ -τ m) atTop (𝓝 1)
    simpa only [neg_zero,exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp tτ.neg
  have hR (m : ℕ) : 0 < R m := exp_pos _
  have hR₁ (m : ℕ) : R m < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (hτ m))
  have hq (m : ℕ) : 0 < (1-R m)/(1+R m) :=
    div_pos (sub_pos.mpr (hR₁ m)) (by have := hR m; positivity)
  have hd (m : ℕ) : 0 < d m := Real.sqrt_pos.mpr (hq m)
  have td : Tendsto d atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall hd⟩
    have hv : Tendsto (fun m ↦ (1-R m)/(1+R m)) atTop (𝓝 (((1:ℝ)-1)/(1+1))) :=
      (tendsto_const_nhds.sub tR).div (tendsto_const_nhds.add tR)
        (by norm_num : (1:ℝ)+1 ≠ 0)
    change Tendsto (Real.sqrt ∘ fun m ↦ (1-R m)/(1+R m)) atTop (𝓝 0)
    simpa only [sub_self,zero_div,Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hv
  have hExp : 2*p ≠ 0 := by omega
  filter_upwards [td.eventually (eventually_noncollidingOUChain_observable_local_absMoment F hExp)] with m hm r hr
  have hd₂ : (d m)^2 = (1-R m)/(1+R m) := Real.sq_sqrt (hq m).le
  have hEq : (r 0:ℝ) = ouIncrementCorrelation (d m) := by
    change (r 0:ℝ) = (1-(d m)^2)/(1+(d m)^2)
    rw [hd₂]
    rw [show (r 0:ℝ) = R m from hr]
    have hN : 1+R m ≠ 0 := by have := hR m; positivity
    have hD : 1+(1-R m)/(1+R m) ≠ 0 := by have := hq m; positivity
    field_simp [hN,hD]
    ring
  obtain ⟨hI,hB⟩ := hm r hEq
  have hv₂ : (R m)^2 + (ouIncrementScale (d m))^2 = 1 := by
    rw [← show (r 0:ℝ) = R m from hr, hEq]
    exact ouIncrementCorrelation_sq_add_scale_sq _
  have hlog := Real.log_le_sub_one_of_pos (pow_pos (hR m) 2)
  rw [pow_two, Real.log_mul (hR m).ne' (hR m).ne'] at hlog
  have hLog : log (R m) = -τ m := log_exp _
  rw [hLog] at hlog
  have hv : (ouIncrementScale (d m))^2 ≤ 2*τ m := by
    rw [pow_two] at hv₂
    linarith only [hv₂,hlog]
  have hvPow : (ouIncrementScale (d m))^(2*p) ≤ 2^p*(τ m)^p := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hv p).trans_eq (by rw [mul_pow])
  have hC : 0 ≤ (∫ z : ℝ, |z|^(2*p) ∂gaussianReal 0 1)+1 :=
    add_nonneg (integral_nonneg fun _ ↦ by positivity) zero_le_one
  refine ⟨hI,hB.trans ?_⟩
  change ((∫ z : ℝ, |z|^(2*p) ∂gaussianReal 0 1)+1)*(ouIncrementScale (d m))^(2*p) ≤
    ouLocalAbsMomentConstant p*(τ m)^p
  exact (mul_le_mul_of_nonneg_left hvPow hC).trans_eq (by unfold ouLocalAbsMomentConstant; ring)

/-- The time-refinement estimate of fourth moments. -/
theorem eventually_noncollidingOUChain_observable_refinement_fourthMoment {n : ℕ}
    (F : OUCoordinateObservable n) {T : ℝ} (hT : 0 < T) :
    ∀ᶠ m : ℕ in atTop,
      ∀ r : ℕ → Ioo (0:ℝ) 1, (r 0:ℝ) = exp (-(T/((m:ℝ)+1))) →
      Integrable (fun ω ↦ (F.observe (ω 0)-F.observe (ω 1))^4)
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, (F.observe (ω 0)-F.observe (ω 1))^4
        ∂noncollidingOUChain (n+1) r) ≤ ouLocalMomentConstant * (T/((m:ℝ)+1))^2 := by
  have hAbs (x : ℝ) : |x|^4 = x^4 :=
    (pow_abs x 4).trans (abs_of_nonneg (by positivity))
  have he : ouLocalAbsMomentConstant 2 = ouLocalMomentConstant := by
    rw [ouLocalAbsMomentConstant,ouLocalMomentConstant]
    simp only [show (2:ℕ)*2=4 by decide,hAbs,show (2:ℝ)^2=4 by norm_num]
  simpa only [show (2:ℕ)*2=4 by decide, hAbs, he] using
    eventually_noncollidingOUChain_observable_refinement_absMoment F (by decide : (2:ℕ) ≠ 0) hT

end HalfSpaceKPZ.Polymer
