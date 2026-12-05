module

public import HalfSpaceKPZ.Polymer.BoundPhaseRatioScale
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.TightNormed

/-! # The Gaussian scale dominates the half-Brownian fluctuations -/

public section

open Filter MeasureTheory Real Set
open scoped Topology NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The square root of the bound-phase gap grows faster than the
KPZ fluctuation scale `t^(1/3)`. -/
theorem tendsto_boundPhaseScale_div_cuberoot (b t x : ℕ → ℝ) {η : ℝ} (hη : 0 < η)
    (ht : ∀ᶠ N in atTop, 0 < t N)
    (hbt : Tendsto (fun N ↦ b N*(t N)^(1/3:ℝ)) atTop atTop)
    (hx : ∀ᶠ N in atTop, η*(b N*t N) ≤ b N*t N-x N) :
    Tendsto (fun N ↦ sqrt (b N*t N-x N)/(t N)^(1/3:ℝ)) atTop atTop := by
  let r (N : ℕ) := (t N)^(1/3:ℝ)
  have h := tendsto_sqrt_atTop.comp (hbt.const_mul_atTop hη)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [ht,hx,hbt.eventually_ge_atTop 0] with N htn hxn hbN
  have hr : 0 < r N := rpow_pos_of_pos htn _
  have hr3 : (r N)^3 = t N := by
    unfold r
    rw [← rpow_mul_natCast htn.le]
    norm_num
  change sqrt (η*(b N*r N)) ≤ sqrt (b N*t N-x N)/r N
  apply (le_div_iff₀ hr).mpr
  calc
    _ = sqrt ((η*(b N*r N))*(r N)^2) := by rw [sqrt_mul (mul_nonneg hη.le hbN),sqrt_sq hr.le]
    _ = sqrt (η*(b N*t N)) := by rw [← hr3]; ring_nf
    _ ≤ _ := sqrt_le_sqrt hxn

/-- If the two scaled half-Brownian log masses are tight, the log of the
truncated two-sided mass, including the factor two from (3.21), is
negligible on the larger bound-phase scale. -/
theorem tendstoInMeasure_boundPhase_log_remainder {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A P Q : ℕ → Ω → ℝ} (mP : ∀ N, Measurable (P N)) (mQ : ∀ N, Measurable (Q N))
    (t d : ℕ → ℝ) (ht : ∀ᶠ N in atTop, 0 < t N) (hd : Tendsto d atTop atTop)
    (hscale : Tendsto (fun N ↦ d N/(t N)^(1/3:ℝ)) atTop atTop)
    (hcompare : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ, 0 < P N ω ∧ 0 < Q N ω ∧
      P N ω ≤ A N ω ∧ A N ω ≤ P N ω+Q N ω)
    (hP : IsTightMeasureSet (range fun N ↦ μ.map (fun ω ↦ (log (P N ω)+t N/24)/(t N)^(1/3:ℝ))))
    (hQ : IsTightMeasureSet (range fun N ↦ μ.map (fun ω ↦ (log (Q N ω)+t N/24)/(t N)^(1/3:ℝ)))) :
    TendstoInMeasure μ (fun N ω ↦ (log (2*A N ω)+t N/24)/d N) atTop 0 := by
  let r (N : ℕ) := (t N)^(1/3:ℝ)
  let p (N : ℕ) (ω : Ω) := (log (P N ω)+t N/24)/r N
  let q (N : ℕ) (ω : Ω) := (log (Q N ω)+t N/24)/r N
  have mp N : Measurable (p N) := ((measurable_log.comp (mP N)).add_const _).div_const _
  have mq N : Measurable (q N) := ((measurable_log.comp (mQ N)).add_const _).div_const _
  have hlog (N : ℕ) (ω : Ω) (hr : 0 < r N) (hp : 0 < P N ω) (hq : 0 < Q N ω)
      (hl : P N ω ≤ A N ω) (hu : A N ω ≤ P N ω+Q N ω) (K : ℝ)
      (hpk : ‖p N ω‖ ≤ K) (hqk : ‖q N ω‖ ≤ K) :
      ‖log (2*A N ω)+t N/24‖ ≤ r N*K+log 4 := by
    have ha := hp.trans_le hl
    have h₀ : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
    have h₄ : log (4:ℝ) = log 2+log 2 := by
      rw [show (4:ℝ) = 2*2 by norm_num,log_mul two_ne_zero two_ne_zero]
    rw [Real.norm_eq_abs] at hpk hqk ⊢
    have hpl := (le_div_iff₀ hr).mp (abs_le.mp hpk).1
    have hpu := (div_le_iff₀ hr).mp (abs_le.mp hpk).2
    have hqu := (div_le_iff₀ hr).mp (abs_le.mp hqk).2
    have he : log (2*A N ω) = log 2+log (A N ω) := log_mul two_ne_zero ha.ne'
    have he₁ := log_le_log hp hl
    refine abs_le.mpr ⟨by linarith, ?_⟩
    have hpe : P N ω ≤ exp (K*r N-t N/24) := by rw [← exp_log hp]; exact exp_le_exp.mpr (by linarith)
    have hqe : Q N ω ≤ exp (K*r N-t N/24) := by rw [← exp_log hq]; exact exp_le_exp.mpr (by linarith)
    have ha' : A N ω ≤ 2*exp (K*r N-t N/24) := by linarith
    have hla := log_le_log ha ha'
    rw [log_mul two_ne_zero (exp_ne_zero _),log_exp] at hla
    linarith
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp only [Pi.zero_apply,sub_zero]
  let K (N : ℕ) := (ε/2)*(d N/r N)
  have hK : Tendsto K atTop atTop := hscale.const_mul_atTop (by positivity)
  have h₁ := (tendsto_measure_norm_gt_of_isTightMeasureSet hP).comp hK
  have h₂ := (tendsto_measure_norm_gt_of_isTightMeasureSet hQ).comp hK
  have hzero := h₁.add h₂
  rw [add_zero] at hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [ht,hd.eventually_gt_atTop 0,(hd.const_div_atTop (log 4)).eventually_lt_const (show 0 < ε/2 by positivity),hcompare]
    with N htn hdN hsmall hc
  let U := {ω | K N < ‖p N ω‖}
  let V := {ω | K N < ‖q N ω‖}
  have hr : 0 < r N := rpow_pos_of_pos htn _
  have hsub : {ω | ε ≤ ‖(log (2*A N ω)+t N/24)/d N‖} ≤ᵐ[μ] U ∪ V := by
    filter_upwards [hc] with ω hω
    intro hω'
    change ε ≤ ‖(log (2*A N ω)+t N/24)/d N‖ at hω'
    by_contra hbad
    have hpk : ‖p N ω‖ ≤ K N := le_of_not_gt fun hp ↦ hbad (Or.inl hp)
    have hqk : ‖q N ω‖ ≤ K N := le_of_not_gt fun hq ↦ hbad (Or.inr hq)
    have h := hlog N ω hr hω.1 hω.2.1 hω.2.2.1 hω.2.2.2 (K N) hpk hqk
    rw [norm_div,Real.norm_of_nonneg hdN.le] at hω'
    have hε' := (le_div_iff₀ hdN).mp hω'
    have hsmall' := (div_lt_iff₀ hdN).mp hsmall
    have hprod : r N*K N = ε/2*d N := by
      unfold K
      field_simp [hr.ne']
    rw [hprod] at h
    linarith
  refine (measure_mono_ae hsub).trans ((measure_union_le U V).trans (add_le_add ?_ ?_))
  · change μ (p N ⁻¹' {z : ℝ | K N < ‖z‖}) ≤ _
    rw [← Measure.map_apply (mp N) (measurableSet_lt measurable_const continuous_norm.measurable)]
    exact le_iSup_of_le (μ.map (p N)) (le_iSup_of_le (mem_range_self N) le_rfl)
  · change μ (q N ⁻¹' {z : ℝ | K N < ‖z‖}) ≤ _
    rw [← Measure.map_apply (mq N) (measurableSet_lt measurable_const continuous_norm.measurable)]
    exact le_iSup_of_le (μ.map (q N)) (le_iSup_of_le (mem_range_self N) le_rfl)

end HalfSpaceKPZ.Polymer
