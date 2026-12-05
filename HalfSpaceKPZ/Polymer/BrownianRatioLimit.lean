module

public import HalfSpaceKPZ.Polymer.StationaryRatioLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Vanishing logarithms of the Brownian ratio integrals -/

public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private instance : CompactSpace (Icc (0:ℝ≥0) 1) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private noncomputable def brownianUnitNorm (p : C(ℝ≥0,ℝ)) : ℝ :=
  ‖p.restrict (Icc (0:ℝ≥0) 1)‖

private theorem measurable_brownianUnitNorm : Measurable brownianUnitNorm :=
  (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).norm.measurable

private theorem brownianUnitNorm_bound (p : C(ℝ≥0,ℝ)) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |p x.toNNReal| ≤ brownianUnitNorm p := by
  let u : Icc (0:ℝ≥0) 1 := ⟨x.toNNReal,by positivity,Real.toNNReal_le_iff_le_coe.mpr hx.2⟩
  change |p x.toNNReal| ≤ ‖p.restrict (Icc (0:ℝ≥0) 1)‖
  rw [← Real.norm_eq_abs]
  exact (p.restrict (Icc (0:ℝ≥0) 1)).norm_coe_le_norm u

/-- With negative drift the stationary ratio is spatially integrable
on the whole half-line almost surely. -/
theorem ae_integrableOn_stationaryRatio {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (cR : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ R.kernel e ω)) (x : ℝ≥0) :
    ∀ᵐ z ∂brownianPathLaw.prod whiteNoiseLaw,
      IntegrableOn (fun y : ℝ ↦ stationarySHEPartition ht R y.toNNReal z / stationarySHEPartition ht R x z)
        (Ioi (0:ℝ)) := by
  obtain ⟨Q,mQ,hQ,hLog⟩ := exists_stationarySHE_brownianPath (-b) ht R mR cR
  have ha : ∀ᵐ p : C(ℝ≥0,ℝ) ∂brownianPathLaw, IntegrableOn
      (fun y : ℝ ↦ exp (p y.toNNReal-b*y)) (Ioi (0:ℝ)) := by
    filter_upwards [ae_brownianDriftPath_le_sup (show 0 < b/2 by positivity)] with p hp
    exact (brownian_negative_drift_integral_bounds p hb (brownianUnitNorm_bound p) hp).1
  filter_upwards [(hQ.measurePreserving mQ).quasiMeasurePreserving.ae ha,
    ae_stationaryRatio_eq_path ht R mR mQ hLog x (Ioi (0:ℝ))] with z hz he
  have hi := hz.const_mul (exp (-(Q z) x+b*(x : ℝ)))
  apply hi.congr
  refine Filter.EventuallyEq.trans ?_ he.symm
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  change exp (-(Q z) x+b*(x : ℝ))*exp ((Q z) y.toNNReal-b*y) =
    exp ((Q z) y.toNNReal-(Q z) x-b*((y.toNNReal : ℝ)-x))
  rw [← exp_add,Real.coe_toNNReal _ (le_of_lt hy)]
  congr 1
  ring

private theorem abs_log_brownianRightRatio_le (p : C(ℝ≥0,ℝ)) {b S : ℝ} (hb : 0 < b)
    (hS : ∀ t : ℝ≥0, p t-(b/2)*(t : ℝ) ≤ S) :
    |log (brownianRightRatio b p)| ≤
      |log (stationaryRatioWindow b)|+|log (2/b)|+brownianUnitNorm p+1+max S 0 := by
  let L := stationaryRatioWindow b
  let M := brownianUnitNorm p
  obtain ⟨_,hl,hu⟩ := brownian_negative_drift_integral_bounds p hb (brownianUnitNorm_bound p) hS
  have hL : 0 < L := stationaryRatioWindow_pos hb
  have hLo := log_le_log (mul_pos hL (exp_pos _)) hl
  have hHi := log_le_log ((mul_pos hL (exp_pos _)).trans_le hl) hu
  rw [log_mul hL.ne' (exp_pos _).ne',log_exp] at hLo
  rw [log_mul (div_pos two_pos hb).ne' (exp_pos _).ne',log_exp] at hHi
  change log L + (-M-1) ≤ log (brownianRightRatio b p) at hLo
  change log (brownianRightRatio b p) ≤ log (2/b)+S at hHi
  change |log (brownianRightRatio b p)| ≤ |log L|+|log (2/b)|+M+1+max S 0
  have hM : 0 ≤ M := norm_nonneg _
  exact abs_le.mpr ⟨by linarith [neg_abs_le (log L),abs_nonneg (log (2/b)),le_max_right S 0],
    by linarith [le_abs_self (log (2/b)),abs_nonneg (log L),le_max_left S 0]⟩

private theorem abs_log_brownianLeftRatio_le (p : C(ℝ≥0,ℝ)) {b : ℝ} (hb : 0 < b) :
    |log (brownianLeftRatio b (stationaryRatioWindow b) p)| ≤
      |log (stationaryRatioWindow b)|+brownianUnitNorm p+1 := by
  let L := stationaryRatioWindow b
  let M := brownianUnitNorm p
  obtain ⟨_,hl,hu⟩ := brownian_positive_drift_window_bounds p hb (brownianUnitNorm_bound p)
  have hL : 0 < L := stationaryRatioWindow_pos hb
  have hLo := log_le_log (mul_pos hL (exp_pos _)) hl
  have hHi := log_le_log ((mul_pos hL (exp_pos _)).trans_le hl) hu
  rw [log_mul hL.ne' (exp_pos _).ne',log_exp] at hLo hHi
  change log L-M ≤ log (brownianLeftRatio b L p) at hLo
  change log (brownianLeftRatio b L p) ≤ log L+(M+1) at hHi
  exact abs_le.mpr ⟨by linarith [neg_abs_le (log L)],by linarith [le_abs_self (log L)]⟩

/-- The logarithms of the Brownian integrals vanish in probability at a
moving scale. The drift may depend on the sequence index. -/
theorem tendstoInMeasure_brownianRatio_logs (b d : ℕ → ℝ)
    (hb : ∀ᶠ N in atTop, 0 < b N) (hd : Tendsto d atTop atTop)
    (hbd : Tendsto (fun N ↦ b N*d N) atTop atTop)
    (hℓ : Tendsto (fun N ↦ log (stationaryRatioWindow (b N))/d N) atTop (𝓝 0))
    (hb' : Tendsto (fun N ↦ log (2/b N)/d N) atTop (𝓝 0)) :
    TendstoInMeasure brownianPathLaw (fun N p ↦ log (brownianRightRatio (b N) p)/d N) atTop 0 ∧
    TendstoInMeasure brownianPathLaw
      (fun N p ↦ log (brownianLeftRatio (b N) (stationaryRatioWindow (b N)) p)/d N) atTop 0 := by
  let W (N : ℕ) (p : C(ℝ≥0,ℝ)) :=
    (|log (stationaryRatioWindow (b N))|+|log (2/b N)|+brownianUnitNorm p+1)/d N
  have hdpos := hd.eventually_gt_atTop 0
  have hW (p : C(ℝ≥0,ℝ)) : Tendsto (fun N ↦ W N p) atTop (𝓝 0) := by
    have h₁ := (continuous_abs.tendsto (0:ℝ)).comp hℓ
    have h₂ := (continuous_abs.tendsto (0:ℝ)).comp hb'
    have h₃ := hd.const_div_atTop (brownianUnitNorm p+1)
    have h : Tendsto (fun N ↦ |log (stationaryRatioWindow (b N))/d N|+|log (2/b N)/d N|+
        (brownianUnitNorm p+1)/d N) atTop (𝓝 0) := by simpa using (h₁.add h₂).add h₃
    refine h.congr' ?_
    filter_upwards [hdpos] with N hN
    unfold W
    rw [abs_div,abs_div,abs_of_pos hN,← add_div,← add_div,add_assoc _ (brownianUnitNorm p) 1]
  have hWμ : TendstoInMeasure brownianPathLaw W atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun N ↦
      (((measurable_brownianUnitNorm.const_add _).add_const 1).div_const (d N)).aestronglyMeasurable)
      (Eventually.of_forall hW)
  let M (N : ℕ) (p : C(ℝ≥0,ℝ)) := max (brownianDriftSup (b N/2) p) 0 / d N
  have hSup (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun N ↦ brownianPathLaw {p | ε ≤ M N p}) atTop (𝓝 0) := by
    have hdec : Tendsto (fun N ↦ exp (-(ε/2)*(b N*d N))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (hbd.const_mul_atTop_of_neg (by linarith : -(ε/2) < 0))
    have hdec' : Tendsto (fun N ↦ ENNReal.ofReal (exp (-(ε/2)*(b N*d N)))) atTop (𝓝 0) :=
      by simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp hdec
    refine tendsto_const_nhds.squeeze' hdec' (Eventually.of_forall fun _ ↦ by simp) ?_
    filter_upwards [hb,hdpos] with N hbn hdn
    have hsub : {p | ε ≤ M N p} ⊆ {p | (ε/2)*d N < brownianDriftSup (b N/2) p} := by
      intro p hp
      have h := (le_div_iff₀ hdn).mp hp
      rcases le_max_iff.mp h with h | h
      · change (ε/2)*d N < brownianDriftSup (b N/2) p
        nlinarith
      · exfalso
        exact (not_le_of_gt (mul_pos hε hdn)) h
    have htail := measure_brownianDriftSup_gt (show 0 < b N/2 by positivity)
      (show 0 < (ε/2)*d N by positivity)
    refine (measure_mono hsub).trans_eq (htail.trans ?_)
    congr 2
    ring
  rw [tendstoInMeasure_iff_norm] at hWμ
  have hboundR : ∀ᶠ N in atTop, ∀ᵐ p ∂brownianPathLaw, |log (brownianRightRatio (b N) p)/d N| ≤ W N p+M N p := by
    filter_upwards [hb,hdpos] with N hbn hdn
    filter_upwards [ae_brownianDriftPath_le_sup (show 0 < b N/2 by positivity)] with p hp
    rw [abs_div,abs_of_pos hdn,← add_div]
    exact div_le_div_of_nonneg_right (abs_log_brownianRightRatio_le p hbn hp) hdn.le
  have hboundL : ∀ᶠ N in atTop, ∀ p, |log (brownianLeftRatio (b N) (stationaryRatioWindow (b N)) p)/d N| ≤ W N p := by
    filter_upwards [hb,hdpos] with N hbn hdn
    intro p
    rw [abs_div,abs_of_pos hdn]
    exact div_le_div_of_nonneg_right ((abs_log_brownianLeftRatio_le p hbn).trans (by
      linarith [abs_nonneg (log (2/b N))])) hdn.le
  constructor
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [Pi.zero_apply,sub_zero,Real.norm_eq_abs]
    have hW' := hWμ (ε/2) (by positivity)
    simp only [Pi.zero_apply,sub_zero] at hW'
    have h0 : Tendsto (fun N ↦ brownianPathLaw {p | ε/2 ≤ ‖W N p‖}+
        brownianPathLaw {p | ε/2 ≤ M N p}) atTop (𝓝 0) :=
      by simpa only [zero_add] using hW'.add (hSup (ε/2) (by positivity))
    refine tendsto_const_nhds.squeeze' h0 (Eventually.of_forall fun _ ↦ by simp) ?_
    filter_upwards [hboundR] with N hN
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hN] with p hp hlarge
    by_contra hsmall
    have he : ε ≤ |log (brownianRightRatio (b N) p)/d N| := hlarge
    have h₁ : ‖W N p‖ < ε/2 := lt_of_not_ge fun h ↦ hsmall (Or.inl h)
    have h₂ : M N p < ε/2 := lt_of_not_ge fun h ↦ hsmall (Or.inr h)
    have h₃ : W N p < ε/2 := (le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using h₁)
    linarith
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [Pi.zero_apply,sub_zero,Real.norm_eq_abs]
    have hW' := hWμ ε hε
    simp only [Pi.zero_apply,sub_zero] at hW'
    refine tendsto_const_nhds.squeeze' hW' (Eventually.of_forall fun _ ↦ by simp) ?_
    filter_upwards [hboundL] with N hN
    exact measure_mono fun p hp ↦ hp.trans ((hN p).trans (le_abs_self _))

end HalfSpaceKPZ.Polymer
