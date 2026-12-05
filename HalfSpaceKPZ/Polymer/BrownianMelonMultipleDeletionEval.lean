module

public import HalfSpaceKPZ.Polymer.BrownianMelonDeletionAccumulation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Pointwise edge stability under a subcritical number of deletions -/

noncomputable section
public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology Asymptotics

namespace HalfSpaceKPZ.Polymer

theorem tendsto_brownianMelon_deletionCount_div_width (q : ℕ → ℕ)
    (hq : Tendsto (fun n : ℕ ↦ (q n:ℝ)/((n:ℝ)+2)^(1/3:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (q n:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hA := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/3)).comp hN
  have h := hq.mul hA
  rw [mul_zero] at h
  refine h.congr fun n ↦ ?_
  let N : ℝ := (n:ℝ)+2
  have hN' : 0 < N := by dsimp [N]; positivity
  change (q n:ℝ)/N^(1/3:ℝ)*N^(-(2/3):ℝ) = (q n:ℝ)/N
  rw [div_eq_mul_inv,← Real.rpow_neg hN'.le,mul_assoc,← Real.rpow_add hN',
    show -(1/3:ℝ)+(-(2/3)) = -1 by norm_num,Real.rpow_neg_one,div_eq_mul_inv]

theorem eventually_brownianMelon_deletionCount_le (q : ℕ → ℕ)
    (hq : Tendsto (fun n : ℕ ↦ (q n:ℝ)/((n:ℝ)+2)^(1/3:ℝ)) atTop (𝓝 0)) (r : ℕ) :
    ∀ᶠ n in atTop, 2*(q n+r)+2 ≤ n := by
  have h := (tendsto_brownianMelon_deletionCount_div_width q hq).eventually_lt_const
    (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [h,eventually_ge_atTop (4*r+8)] with n hn hr
  have hN : 0 < (n:ℝ)+2 := by positivity
  have hq' := (div_lt_iff₀ hN).mp hn
  have hr' : (4:ℝ)*r+8 ≤ n := by exact_mod_cast hr
  have h : (2:ℝ)*(q n+r)+2 ≤ n := by linarith only [hq',hr']
  exact_mod_cast h

/-- A growing deletion count satisfying the proposed logarithmic condition
also satisfies the weaker hypothesis used by the first moment argument. -/
theorem tendsto_brownianMelon_deletionCount_of_log (q : ℕ → ℕ)
    (hq : (fun n : ℕ ↦ (q n:ℝ)*log ((q n:ℝ)+1)) =o[atTop]
      fun n : ℕ ↦ ((n:ℝ)+2)^(1/3:ℝ)) :
    Tendsto (fun n : ℕ ↦ (q n:ℝ)/((n:ℝ)+2)^(1/3:ℝ)) atTop (𝓝 0) := by
  have h := hq.tendsto_div_nhds_zero.div_const (log 2)
  rw [zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ by positivity) fun n ↦ ?_
  let S := ((n:ℝ)+2)^(1/3:ℝ)
  have hS : 0 < S := by dsimp [S]; positivity
  have hL : 0 < log 2 := log_pos (by norm_num)
  change (q n:ℝ)/S ≤ ((q n:ℝ)*log ((q n:ℝ)+1)/S)/log 2
  by_cases hz : q n = 0
  · simp [hz]
  apply (le_div_iff₀ hL).mpr
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hS.le
  have hq' : (1:ℝ) ≤ (q n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) (by linarith only [hq']))
    (Nat.cast_nonneg _)

/-- Delete the first `q` drivers from a melon of width `n+2`, in the
deterministic edge chart of the full melon. -/
@[expose] def standardAiryEdgeBrownianMelonMultipleDeletedPaths (n q : ℕ)
    (w : ℕ → C(ℝ≥0,ℝ)) :=
  let N : ℝ := (n:ℝ)+2
  brownianMelonRescaledPaths (n+1-q) N (2*N^(2/3:ℝ)) (N^(-(1/3):ℝ))
    (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ)) (fun i ↦ w (q+i))

theorem measurable_standardAiryEdgeBrownianMelonMultipleDeletedPaths (n q : ℕ) :
    Measurable (standardAiryEdgeBrownianMelonMultipleDeletedPaths n q) :=
  (measurable_brownianMelonRescaledPaths ..).comp (Measurable.of_eval fun j ↦ measurable_pi_apply (q+j))

private theorem standardAiryEdgeBrownianMelonMultipleDeletedPaths_eval
    (n q r : ℕ) (x : ℝ) (hx : 0 < standardBrownianEdgeTime (n+1) x)
    (w : ℕ → C(ℝ≥0,ℝ)) :
    standardAiryEdgeBrownianMelonPaths (n+1) w r x-
      standardAiryEdgeBrownianMelonMultipleDeletedPaths n q w r x =
      ((n:ℝ)+2)^(-(1/3):ℝ)*
        (brownianMelonSuffixTerminalValue (n+1) 0 (standardBrownianEdgeTime (n+1) x).toNNReal r w-
          brownianMelonSuffixTerminalValue (n+1) q (standardBrownianEdgeTime (n+1) x).toNNReal r w) := by
  unfold standardAiryEdgeBrownianMelonPaths standardAiryEdgeBrownianMelonMultipleDeletedPaths
    brownianMelonRescaledPaths lineEnsembleAffineRescale brownianMelonSuffixTerminalValue
  rw [Real.coe_toNNReal _ hx.le]
  simp only [ContinuousMap.coe_mk,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,
    Nat.sub_zero,Nat.zero_add,standardBrownianEdgeTime]
  have he : (fun j ↦ brownianMelonDriverLines (fun i ↦ w (q+i)) j) =
      (fun j ↦ brownianMelonDriverLines w (q+j)) := rfl
  rw [← he]
  ring

/-- At any fixed Airy edge time and rank, deleting (o(n^{1/3}))
drivers changes the charted height by a term tending to zero in probability. -/
theorem tendstoInMeasure_standardAiryEdgeBrownianMelon_sub_multiple_deleted_eval
    (q : ℕ → ℕ) (hq : Tendsto (fun n : ℕ ↦ (q n:ℝ)/((n:ℝ)+2)^(1/3:ℝ)) atTop (𝓝 0))
    (r : ℕ) (x : ℝ) :
    TendstoInMeasure brownianMelonDriverLaw (fun n w ↦
      standardAiryEdgeBrownianMelonPaths (n+1) w r x-
        standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n) w r x) atTop (fun _ ↦ 0) := by
  let μ := brownianMelonDriverLaw
  let N (n : ℕ) : ℝ := (n:ℝ)+2
  let S (n : ℕ) := (N n)^(1/3:ℝ)
  let T (n : ℕ) := (standardBrownianEdgeTime (n+1) x).toNNReal
  let H (n : ℕ) (w : ℕ → C(ℝ≥0,ℝ)) :=
    brownianMelonSuffixTerminalValue (n+1) 0 (T n) r w-
      brownianMelonSuffixTerminalValue (n+1) (q n) (T n) r w
  rw [tendstoInMeasure_iff_norm]
  simp only [sub_zero,Real.norm_eq_abs]
  intro a ha
  let C : ℝ := (2:ℝ)^r*24
  let B (n : ℕ) := ENNReal.ofReal ((C/a)*((q n:ℝ)/S n))
  have hB : Tendsto B atTop (𝓝 0) := by
    have h := hq.const_mul (C/a)
    rw [mul_zero] at h
    have h' := (ENNReal.continuous_ofReal.tendsto 0).comp h
    rw [ENNReal.ofReal_zero] at h'
    exact h'
  have hB' := (tendsto_measure_brownianMelonDriverTerminalDiameter_gt x).add hB
  rw [zero_add] at hB'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB'
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  have hTime : ∀ᶠ n : ℕ in atTop, 0 < standardBrownianEdgeTime (n+1) x :=
    (tendsto_add_atTop_nat 1).eventually (eventually_standardBrownianEdgeTime_pos x)
  filter_upwards [hTime,eventually_brownianMelon_deletionCount_le q hq r] with n hn hqn
  have hT : 0 < T n := Real.toNNReal_pos.mpr hn
  let A := {w | brownianMelonDriverTerminalDiameter n (T n) w ≤ 6*N n}
  let E := {w | a*S n ≤ |H n w|}
  have hS : 0 < S n := Real.rpow_pos_of_pos (by dsimp [N]; positivity) _
  have mH : Measurable (H n) := (measurable_brownianMelonSuffixTerminalValue ..).sub
    (measurable_brownianMelonSuffixTerminalValue ..)
  have mAbs : Measurable (fun w ↦ |H n w|) := continuous_abs.measurable.comp mH
  have mE : MeasurableSet E := measurableSet_le measurable_const mAbs
  have hMarkov : μ (E ∩ A) ≤ B n := by
    rw [← Measure.restrict_apply mE]
    have hC := lintegral_brownianMelonSuffixTerminalValue_sub_le n (q n) r hqn hT
      (show (0:ℝ) < 6 by norm_num)
    have hAS : 0 < a*S n := mul_pos ha hS
    have hE : E = {w | ENNReal.ofReal (a*S n) ≤ ENNReal.ofReal |H n w|} := by
      ext w
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).symm
    rw [hE]
    refine (meas_ge_le_lintegral_div mAbs.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.mpr hAS).ne' ENNReal.ofReal_ne_top).trans ?_
    have hC' : (∫⁻ w in A, ENNReal.ofReal |H n w| ∂μ) ≤
        (q n:ℝ≥0∞)*ENNReal.ofReal C := by
      simpa only [A,H,N,C,show (4:ℝ)*6 = 24 by norm_num] using hC
    refine (ENNReal.div_le_div hC' le_rfl).trans_eq ?_
    unfold B
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_div_of_pos hAS]
    congr 1
    ring
  have hComp (w : ℕ → C(ℝ≥0,ℝ)) :
      |standardAiryEdgeBrownianMelonPaths (n+1) w r x-
        standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n) w r x| = |H n w|/S n := by
    rw [standardAiryEdgeBrownianMelonMultipleDeletedPaths_eval n (q n) r x hn]
    change |(N n)^(-(1/3):ℝ)*H n w| = _
    rw [Real.rpow_neg (by dsimp [N]; positivity),abs_mul,abs_of_nonneg (inv_nonneg.mpr hS.le),
      inv_mul_eq_div]
  refine (measure_mono (t := Aᶜ ∪ (E ∩ A)) ?_).trans ((measure_union_le _ _).trans ?_)
  · intro w hw
    have he : a ≤ |standardAiryEdgeBrownianMelonPaths (n+1) w r x-
      standardAiryEdgeBrownianMelonMultipleDeletedPaths n (q n) w r x| := hw
    rw [hComp] at he
    by_cases hA : w ∈ A
    · exact Or.inr ⟨(le_div_iff₀ hS).mp he,hA⟩
    · exact Or.inl hA
  · have hA : Aᶜ = {w | 6*N n < brownianMelonDriverTerminalDiameter n (T n) w} := by
      ext w
      change (¬ brownianMelonDriverTerminalDiameter n (T n) w ≤ 6*N n) ↔ _
      exact not_le
    rw [hA]
    exact add_le_add le_rfl hMarkov

end HalfSpaceKPZ.Polymer
