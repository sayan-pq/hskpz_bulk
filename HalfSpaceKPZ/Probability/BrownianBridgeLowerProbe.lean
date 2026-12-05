module

public import HalfSpaceKPZ.Probability.BridgeBarrier
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Algebra.Order.Field

/-! # Probing a lower Gibbs barrier with a rare bridge dip -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- The reference Brownian driver gives a pinned path that crosses below the lower wall. -/
@[expose] def brownianBridgeCrossesLower (σ : ℝ) (T : ℝ≥0) (x y : ℝ)
    (lower : C(ℝ≥0,ℝ)) : Set C(ℝ≥0,ℝ) :=
  {p | ∃ u ≤ T, scaledBrownianBridgePath σ T x y p u < lower u}

theorem measurableSet_brownianBridgeCrossesLower (σ : ℝ) (T : ℝ≥0) (x y : ℝ)
    (lower : C(ℝ≥0,ℝ)) : MeasurableSet (brownianBridgeCrossesLower σ T x y lower) := by
  have hEval (s : ℝ≥0) : Continuous (fun p : C(ℝ≥0,ℝ) ↦ scaledBrownianBridgePath σ T x y p s) := by
    simp only [scaledBrownianBridgePath,smul_apply,smul_eq_mul,brownianBridgePath,
      ContinuousMap.coe_mk,bridge,centeredBridge]
    fun_prop
  have hEq : brownianBridgeCrossesLower σ T x y lower =
      ⋃ u : Iic T, {p | scaledBrownianBridgePath σ T x y p u.val < lower u.val} := by
    ext p
    simp only [brownianBridgeCrossesLower,mem_ofPred_eq,mem_iUnion,Subtype.exists]
    constructor
    · rintro ⟨u, hu, hr⟩
      exact ⟨u, hu, hr⟩
    · rintro ⟨u, hu, hr⟩
      exact ⟨u, hu, hr⟩
  rw [hEq]
  exact (isOpen_iUnion fun u : Iic T ↦ isOpen_lt (hEval u.val) continuous_const).measurableSet

theorem brownianBridgeCrossesLower_mono (σ : ℝ) (T : ℝ≥0) (x y : ℝ)
    {lower upper : C(ℝ≥0,ℝ)} (h : ∀ u ≤ T, lower u ≤ upper u) :
    brownianBridgeCrossesLower σ T x y lower ⊆ brownianBridgeCrossesLower σ T x y upper :=
  fun _ ⟨u, hu, hp⟩ ↦ ⟨u, hu, hp.trans_le (h u hu)⟩

/-- The reference Brownian driver gives a pinned path that dips below `r`. -/
@[expose] def brownianBridgeDip (σ : ℝ) (T : ℝ≥0) (x y r : ℝ) : Set C(ℝ≥0,ℝ) :=
  brownianBridgeCrossesLower σ T x y (ContinuousMap.const _ r)

theorem measurableSet_brownianBridgeDip (σ : ℝ) (T : ℝ≥0) (x y r : ℝ) :
    MeasurableSet (brownianBridgeDip σ T x y r) :=
  measurableSet_brownianBridgeCrossesLower σ T x y _

/-- Reflection gives the exact positive mass of this rare dip. -/
theorem measure_brownianBridgeDip {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    {x y r : ℝ} (hx : r < x) (hy : r < y) :
    brownianPathLaw (brownianBridgeDip σ T x y r) =
      ENNReal.ofReal (exp (-2*(x-r)*(y-r)/(σ^2*(T:ℝ)))) := by
  let B := brownianBridgeDip σ T x y r
  have hC : Bᶜ = {p | ∀ u ≤ T, r ≤ scaledBrownianBridgePath σ T x y p u} := by
    ext p
    simp only [B,brownianBridgeDip,brownianBridgeCrossesLower,ContinuousMap.const_apply,
      mem_compl_iff,mem_ofPred_eq,not_exists,not_and,not_lt]
  let F := ENNReal.ofReal (exp (-2*(x-r)*(y-r)/(σ^2*(T:ℝ))))
  have hF : F ≤ 1 := by
    exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sub_pos.mpr hx,sub_pos.mpr hy]) (by positivity)))
  have h := measure_scaledBrownianBridgePath_ge (x := x) (y := y) hσ hT r
  rw [← hC,ite_eq_left (lt_min hx hy)] at h
  have hCC := measure_compl (μ := brownianPathLaw)
    (measurableSet_brownianBridgeDip σ T x y r).compl (measure_ne_top _ _)
  rw [compl_compl,measure_univ] at hCC
  change brownianPathLaw B = F
  rw [hCC,h]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top hF

/-- The free dip mass with thresholds on either side of the pinned endpoints. -/
@[expose] def brownianBridgeDipProbability (σ : ℝ) (T : ℝ≥0) (x y r : ℝ) : ℝ≥0∞ :=
  if r < min x y then ENNReal.ofReal (exp (-2*(x-r)*(y-r)/(σ^2*(T:ℝ)))) else 1

theorem measurable_brownianBridgeDipProbability (σ : ℝ) (T : ℝ≥0) (r : ℝ) :
    Measurable (fun xy : ℝ × ℝ ↦ brownianBridgeDipProbability σ T xy.1 xy.2 r) := by
  unfold brownianBridgeDipProbability
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.min measurable_snd))
    (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)) measurable_const

theorem measure_brownianBridgeDip_eq_probability {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0}
    (hT : 0 < T) (x y r : ℝ) :
    brownianPathLaw (brownianBridgeDip σ T x y r) = brownianBridgeDipProbability σ T x y r := by
  unfold brownianBridgeDipProbability
  by_cases h : r < min x y
  · rw [ite_eq_left h]
    exact measure_brownianBridgeDip hσ hT (lt_min_iff.mp h).1 (lt_min_iff.mp h).2
  · rw [ite_eq_right h]
    let B := brownianBridgeDip σ T x y r
    have hC : Bᶜ = {p | ∀ u ≤ T, r ≤ scaledBrownianBridgePath σ T x y p u} := by
      ext p
      simp only [B, brownianBridgeDip, brownianBridgeCrossesLower, ContinuousMap.const_apply,
        mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt]
    have h0 : brownianPathLaw Bᶜ = 0 := by
      rw [hC, measure_scaledBrownianBridgePath_ge hσ hT, ite_eq_right h]
    have hB := measure_compl (μ := brownianPathLaw)
      (measurableSet_brownianBridgeDip σ T x y r).compl (measure_ne_top _ _)
    rw [compl_compl, measure_univ, h0, tsub_zero] at hB
    exact hB

theorem brownianBridgeDipProbability_ne_zero (σ : ℝ) (T : ℝ≥0) (x y r : ℝ) :
    brownianBridgeDipProbability σ T x y r ≠ 0 := by
  unfold brownianBridgeDipProbability
  split
  · exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  · exact one_ne_zero

/-- Conditional on the bridge dipping below `r`, a lower dip at `q<r`
has exponentially small probability on a short window. -/
theorem cond_brownianBridgeDip_below_le {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    {x y q r : ℝ} (hx : r < x) (hy : r < y) (hq : q < r) :
    brownianPathLaw[brownianBridgeDip σ T x y q | brownianBridgeDip σ T x y r] ≤
      ENNReal.ofReal (exp (-2*(r-q)^2/(σ^2*(T:ℝ)))) := by
  have hSub : brownianBridgeDip σ T x y q ⊆ brownianBridgeDip σ T x y r :=
    fun _ ⟨u,hu,h⟩ ↦ ⟨u,hu,h.trans hq⟩
  have hScale : 0 < σ^2*(T:ℝ) := by positivity
  rw [cond_apply (measurableSet_brownianBridgeDip σ T x y r),inter_eq_right.mpr hSub,
    measure_brownianBridgeDip hσ hT hx hy,measure_brownianBridgeDip hσ hT (hq.trans hx) (hq.trans hy),
    ← ENNReal.ofReal_inv_of_pos (exp_pos _),← ENNReal.ofReal_mul (inv_nonneg.mpr (exp_nonneg _)),
    ← div_eq_inv_mul,← exp_sub]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq.le)
      (add_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy.le))]) hScale.le

/-- A wall below the probe level is crossed with exponentially small conditional mass. -/
theorem cond_brownianBridgeCrossesLower_le_of_le {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) {x y q r : ℝ} (hx : r < x) (hy : r < y) (hq : q < r)
    {lower : C(ℝ≥0,ℝ)} (hlower : ∀ u ≤ T, lower u ≤ q) :
    brownianPathLaw[brownianBridgeCrossesLower σ T x y lower | brownianBridgeDip σ T x y r] ≤
      ENNReal.ofReal (exp (-2*(r-q)^2/(σ^2*(T:ℝ)))) :=
  (measure_mono (μ := brownianPathLaw[|brownianBridgeDip σ T x y r])
    (brownianBridgeCrossesLower_mono σ T x y (upper := ContinuousMap.const _ q) hlower)).trans
    (cond_brownianBridgeDip_below_le hσ hT hx hy hq)

/-- A probe below the entire wall cannot occur in a bridge avoiding that wall. -/
theorem cond_brownianBridgeAvoidsLower_eq_zero_of_le {σ : ℝ} {T : ℝ≥0} {x y r : ℝ}
    {lower : C(ℝ≥0,ℝ)} (hlower : ∀ u ≤ T, r ≤ lower u) :
    brownianPathLaw[(brownianBridgeCrossesLower σ T x y lower)ᶜ | brownianBridgeDip σ T x y r] = 0 := by
  have h := brownianBridgeCrossesLower_mono σ T x y (lower := ContinuousMap.const _ r) hlower
  have hEmpty : brownianBridgeDip σ T x y r ∩ (brownianBridgeCrossesLower σ T x y lower)ᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hp ↦ hp.2 (h hp.1)
  rw [cond_apply (measurableSet_brownianBridgeDip σ T x y r), hEmpty, measure_empty, mul_zero]

end HalfSpaceKPZ
