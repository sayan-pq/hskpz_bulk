module

public import HalfSpaceKPZ.Polymer.DistributionFromCDF
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Removing Gumbel smoothing in a real weak limit -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The cumulative function obtained by adding a scaled standard Gumbel
variable, expressed directly as a bounded integral. -/
@[expose] noncomputable def gumbelSmoothedCDF (μ : Measure ℝ) (κ s : ℝ) : ℝ :=
  ∫ x, exp (-exp (κ*(x-s))) ∂μ

private theorem integrable_gumbelTest (μ : Measure ℝ) [IsFiniteMeasure μ] (κ s : ℝ) :
    Integrable (fun x ↦ exp (-exp (κ*(x-s)))) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (by fun_prop : Continuous (fun x : ℝ ↦ exp (-exp (κ*(x-s))))).aestronglyMeasurable
  · exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (exp_nonneg _)]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (exp_nonneg _))

/-- A shifted Gumbel-smoothed CDF bounds the true CDF from above. -/
theorem cdf_upper_of_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ δ s : ℝ}
    (hκ : 0 ≤ κ) : cdf μ s ≤ gumbelSmoothedCDF μ κ (s+δ) / exp (-exp (-κ*δ)) := by
  apply (le_div_iff₀ (exp_pos _)).mpr
  rw [cdf_eq_real,← smul_eq_mul,← integral_indicator_const _ measurableSet_Iic]
  apply integral_mono ((integrable_const _).indicator measurableSet_Iic) (integrable_gumbelTest μ κ _)
  intro x
  by_cases hx : x ≤ s
  · rw [indicator_of_mem (show x ∈ Iic s from hx)]
    apply exp_le_exp.mpr
    apply neg_le_neg
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hκ (sub_nonneg.mpr hx)]
  · rw [indicator_of_notMem (show x ∉ Iic s from hx)]
    exact exp_nonneg _

private theorem cdf_lower_of_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ δ s : ℝ}
    (hκ : 0 ≤ κ) : gumbelSmoothedCDF μ κ (s-δ) - exp (-exp (κ*δ)) ≤ cdf μ s := by
  rw [sub_le_iff_le_add,cdf_eq_real,← integral_indicator_one measurableSet_Iic]
  have hi : Integrable ((Iic s).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hI : (∫ x, (Iic s).indicator (1 : ℝ → ℝ) x + exp (-exp (κ*δ)) ∂μ) =
      (∫ x, (Iic s).indicator (1 : ℝ → ℝ) x ∂μ) + exp (-exp (κ*δ)) := by
    rw [integral_add hi (integrable_const _),integral_const]
    simp [measureReal_def]
  rw [← hI]
  apply integral_mono (integrable_gumbelTest μ κ _) (hi.add (integrable_const _))
  intro x
  change exp (-exp (κ*(x-(s-δ)))) ≤ (Iic s).indicator (1 : ℝ → ℝ) x + exp (-exp (κ*δ))
  by_cases hx : x ≤ s
  · rw [indicator_of_mem (show x ∈ Iic s from hx)]
    exact (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_nonneg _))).trans (le_add_of_nonneg_right (exp_nonneg _))
  · rw [indicator_of_notMem (show x ∉ Iic s from hx),zero_add]
    apply exp_le_exp.mpr
    apply neg_le_neg
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hκ (sub_nonneg.mpr (le_of_not_ge hx))]

/-- The complementary CDF is bounded by the shifted complementary smoothed
CDF with the exact Gumbel error factor. -/
theorem one_sub_cdf_upper_of_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ] {κ δ s : ℝ}
    (hκ : 0 ≤ κ) : 1-cdf μ s ≤
      (1-gumbelSmoothedCDF μ κ (s-δ))/(1-exp (-exp (κ*δ))) := by
  let c := exp (-exp (κ*δ))
  have hc : 0 < 1-c := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (exp_pos _)))
  apply (le_div_iff₀ hc).mpr
  have hi : Integrable ((Iic s).indicator (fun _ : ℝ ↦ 1-c)) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have h := integral_mono (integrable_gumbelTest μ κ (s-δ)) (hi.add (integrable_const c)) (fun x ↦ by
    change exp (-exp (κ*(x-(s-δ)))) ≤ (Iic s).indicator (fun _ : ℝ ↦ 1-c) x+c
    by_cases hx : x ≤ s
    · rw [indicator_of_mem (show x ∈ Iic s from hx),sub_add_cancel]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (exp_nonneg _))
    · rw [indicator_of_notMem (show x ∉ Iic s from hx),zero_add]
      apply exp_le_exp.mpr
      apply neg_le_neg
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg hκ (sub_nonneg.mpr (le_of_not_ge hx))])
  change gumbelSmoothedCDF μ κ (s-δ) ≤ ∫ x, (Iic s).indicator (fun _ : ℝ ↦ 1-c) x+c ∂μ at h
  rw [integral_add hi (integrable_const c),integral_indicator_const _ measurableSet_Iic,
    integral_const,smul_eq_mul,← cdf_eq_real] at h
  have hU : μ.real univ = 1 := by simp [measureReal_def]
  rw [hU,one_smul] at h
  linarith

/-- If the inverse Gumbel scale diverges, a continuous limiting CDF for the
smoothed integrals also gives weak convergence of the underlying laws. -/
theorem tendsto_probabilityMeasure_of_gumbelSmoothedCDF {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {κ : ι → ℝ}
    (hκ : Tendsto κ l atTop) (hν : Continuous (cdf (ν : Measure ℝ)))
    (h : ∀ s : ℝ, Tendsto (fun i ↦ gumbelSmoothedCDF (μ i : Measure ℝ) (κ i) s) l
      (𝓝 (cdf (ν : Measure ℝ) s))) : Tendsto μ l (𝓝 ν) := by
  apply tendsto_probabilityMeasure_of_cdf_rat
  intro q
  let s := (q:ℝ)
  let F x := cdf (ν : Measure ℝ) x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hν.continuousAt (x := s)) (ε/2) (by linarith)
  let d := δ/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hnear₁ : dist (F (s-d)) (F s) < ε/2 := hnear (by rw [Real.dist_eq]; dsimp [d]; rw [show s-δ/2-s = -(δ/2) by ring,abs_neg,abs_of_pos (by positivity)]; linarith)
  have hnear₂ : dist (F (s+d)) (F s) < ε/2 := hnear (by rw [Real.dist_eq]; dsimp [d]; rw [show s+δ/2-s = δ/2 by ring,abs_of_pos (by positivity)]; linarith)
  have hG : Tendsto (fun i ↦ exp (-exp (κ i*d))) l (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_exp_atTop.comp (hκ.atTop_mul_const hd)))
  have hE : Tendsto (fun i ↦ exp (-κ i*d)) l (𝓝 0) := by
    have hT := tendsto_exp_atBot.comp (hκ.atTop_mul_const_of_neg (neg_neg_of_pos hd))
    change Tendsto (fun i ↦ exp (κ i * -d)) l (𝓝 0) at hT
    simpa only [mul_neg,neg_mul] using hT
  have hD : Tendsto (fun i ↦ exp (-exp (-κ i*d))) l (𝓝 1) := by
    have hT := continuous_exp.continuousAt.tendsto.comp hE.neg
    change Tendsto (fun i ↦ exp (-exp (-κ i*d))) l (𝓝 (exp (-0))) at hT
    simpa only [neg_zero,exp_zero] using hT
  have hLo : Tendsto (fun i ↦ gumbelSmoothedCDF (μ i : Measure ℝ) (κ i) (s-d)-exp (-exp (κ i*d))) l
      (𝓝 (F (s-d))) := by
    have hT := (h (s-d)).sub hG
    change Tendsto (fun i ↦ gumbelSmoothedCDF (μ i : Measure ℝ) (κ i) (s-d)-exp (-exp (κ i*d))) l
      (𝓝 (F (s-d)-0)) at hT
    simpa only [sub_zero] using hT
  have hHi : Tendsto (fun i ↦ gumbelSmoothedCDF (μ i : Measure ℝ) (κ i) (s+d)/exp (-exp (-κ i*d))) l
      (𝓝 (F (s+d))) := by
    have hT := (h (s+d)).div hD one_ne_zero
    change Tendsto (fun i ↦ gumbelSmoothedCDF (μ i : Measure ℝ) (κ i) (s+d)/exp (-exp (-κ i*d))) l
      (𝓝 (F (s+d)/1)) at hT
    simpa only [div_one] using hT
  rw [Real.dist_eq,abs_lt] at hnear₁ hnear₂
  filter_upwards [hκ.eventually_ge_atTop 0,hLo.eventually_const_lt (show F s-ε < F (s-d) by linarith [hnear₁.1]),
    hHi.eventually_lt_const (show F (s+d) < F s+ε by linarith [hnear₂.2])] with i hi hlo hhi
  rw [Real.dist_eq,abs_lt]
  change -ε < cdf (μ i : Measure ℝ) s-F s ∧ cdf (μ i : Measure ℝ) s-F s < ε
  constructor
  · linarith [hlo.trans_le (cdf_lower_of_gumbel (μ i : Measure ℝ) hi)]
  · linarith [(cdf_upper_of_gumbel (μ i : Measure ℝ) hi).trans_lt hhi]

end HalfSpaceKPZ.Polymer
