module

public import HalfSpaceKPZ.Polymer.BrownianPitmanRecordDisintegration
public import HalfSpaceKPZ.Polymer.BrownianPitmanPathUpdate
import HalfSpaceKPZ.Probability.GaussianMoment
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A quantitative rank-one late-clock bound -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The reflected endpoint density yields the exact marginal distribution
of a Brownian maximum as the Gaussian mass of a symmetric interval. -/
theorem measure_brownianRunningMaximum_le_eq_heatInterval
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    brownianPathLaw {p | brownianRunningMaximum T p ≤ a} =
      ∫⁻ z in Ico (-a) a, ENNReal.ofReal (heatKernel T z) := by
  let D (z : ℝ) := ENNReal.ofReal (heatKernel T z)
  have mD : Measurable D := (continuous_heatKernel T).measurable.ennreal_ofReal
  have hCDF := measure_brownianEndpoint_runningMaximum_le hT (V := univ) MeasurableSet.univ a
  simp only [mem_univ,true_and,Measure.restrict_univ] at hCDF
  have hFn : (fun b : ℝ ↦ if max 0 b < a then
      ENNReal.ofReal (heatKernel T b-heatKernel T (2*a-b)) else 0) =
      (Iio a).indicator (fun z ↦ ENNReal.ofReal (heatKernel T z-heatKernel T (2*a-z))) := by
    funext z
    by_cases hz : z < a <;> simp [max_lt_iff,ha,hz]
  let J : ℝ → ℝ := fun z ↦ 2*a-z
  have hJ : MeasurePreserving J volume volume := Measure.measurePreserving_sub_left volume (2*a)
  have hI : ∫⁻ z in Iio a, D (J z) = ∫⁻ z in Iio (-a), D z := by
    have hI₁ : ∫⁻ z in Iio a, D (J z) = ∫⁻ z in Ioi a, D z := by
      have he : (Iio a).indicator (fun z ↦ D (J z)) = (Ioi a).indicator D ∘ J := by
        funext z
        have hl : J z ∈ Ioi a ↔ z ∈ Iio a := by
          change a < 2*a-z ↔ z < a
          constructor <;> intro h <;> linarith
        by_cases hz : z ∈ Iio a <;>
          simp [hz,show J z ∈ Ioi a ↔ z ∈ Iio a from hl,Function.comp_apply]
      rw [← lintegral_indicator measurableSet_Iio,he]
      simpa only [Function.comp_apply,lintegral_indicator measurableSet_Ioi] using
        hJ.lintegral_comp (mD.indicator measurableSet_Ioi)
    rw [hI₁]
    have hN : MeasurePreserving (fun z : ℝ ↦ -z) volume volume := by
      simpa only [zero_sub] using Measure.measurePreserving_sub_left volume (0:ℝ)
    have he : (Ioi a).indicator D = (Iio (-a)).indicator D ∘ fun z : ℝ ↦ -z := by
      funext z
      have hl : -z ∈ Iio (-a) ↔ z ∈ Ioi a := neg_lt_neg_iff
      by_cases hz : z ∈ Ioi a <;>
        simp [hz,hl,Function.comp_apply,D,heatKernel_neg]
    rw [← lintegral_indicator measurableSet_Ioi,he]
    simpa only [Function.comp_apply,lintegral_indicator measurableSet_Iio] using
      hN.lintegral_comp (mD.indicator measurableSet_Iio)
  have hBalance :
      (∫⁻ z in Iio a, ENNReal.ofReal (heatKernel T z-heatKernel T (J z))) +
        (∫⁻ z in Iio a, D (J z)) = ∫⁻ z in Iio a, D z := by
    have mB : Measurable (fun z : ℝ ↦ ENNReal.ofReal (heatKernel T z-heatKernel T (J z))) :=
      ((continuous_heatKernel T).measurable.sub ((continuous_heatKernel T).measurable.comp hJ.measurable)).ennreal_ofReal
    have mJ : Measurable (D ∘ J) := mD.comp hJ.measurable
    rw [← lintegral_add_left mB]
    apply setLIntegral_congr_fun measurableSet_Iio
    intro z hz
    have hZ : z < a := hz
    have hHeat : heatKernel T (J z) ≤ heatKernel T z := by
      rw [heatKernel_apply,heatKernel_apply]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp only [J]
      nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hZ.le)]
    change ENNReal.ofReal (heatKernel T z-heatKernel T (J z))+
      ENNReal.ofReal (heatKernel T (J z)) = ENNReal.ofReal (heatKernel T z)
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hHeat) (heatKernel_nonneg T _),sub_add_cancel]
  have hSplit : Iio (-a) ∪ Ico (-a) a = Iio a := by
    ext z
    simp only [mem_union,mem_Iio,mem_Ico]
    constructor
    · rintro (h|h)
      · linarith only [ha,h]
      · exact h.2
    · intro h
      exact (lt_or_ge z (-a)).elim Or.inl (fun hz ↦ Or.inr ⟨hz,h⟩)
  have hDisj : Disjoint (Iio (-a)) (Ico (-a) a) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ (not_lt_of_ge hy.1) hx
  rw [hI] at hBalance
  conv at hBalance => rhs; rw [← hSplit,lintegral_union measurableSet_Ico hDisj]
  have hFin : (∫⁻ z in Iio (-a), D z) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (heatKernel_nonneg T))).mp
      (integrable_heatKernel T).hasFiniteIntegral
  have hEq : (∫⁻ z in Iio a, ENNReal.ofReal (heatKernel T z-heatKernel T (J z))) =
      ∫⁻ z in Ico (-a) a, D z := by
    exact (ENNReal.add_right_inj hFin).mp (by
      rwa [add_comm (∫⁻ z in Iio a, ENNReal.ofReal (heatKernel T z-heatKernel T (J z)))] at hBalance)
  rw [hCDF,hFn,lintegral_indicator measurableSet_Iio]
  exact hEq

private theorem brownianRunningMaximum_reversed (s : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    brownianRunningMaximum s (reversedBrownianPath s p) = brownianRunningMaximum s p-p s := by
  apply le_antisymm
  · apply (brownianRunningMaximum_le_iff ..).mpr
    intro u hu
    change p (s-u)-p (max s u) ≤ brownianRunningMaximum s p-p s
    rw [max_eq_left hu]
    exact sub_le_sub_right ((brownianRunningMaximum_le_iff ..).mp le_rfl _ tsub_le_self) _
  · apply sub_le_iff_le_add.mpr
    apply (brownianRunningMaximum_le_iff ..).mpr
    intro u hu
    have h := (brownianRunningMaximum_le_iff s (reversedBrownianPath s p) _).mp le_rfl
      (s-u) tsub_le_self
    change p (s-(s-u))-p (max s (s-u)) ≤ _ at h
    rw [tsub_tsub_cancel_of_le hu,max_eq_left tsub_le_self] at h
    exact sub_le_iff_le_add.mp h

private theorem measure_brownianDrawdown_le_eq_endpoint_interval
    {s : ℝ≥0} (hs : 0 < s) {a : ℝ} (ha : 0 < a) :
    brownianPathLaw {p | brownianRunningMaximum s p-p s ≤ a} =
      brownianPathLaw {p | p s ∈ Ico (-a) a} := by
  let G := reversedBrownianPath s
  let V : Set C(ℝ≥0,ℝ) := {p | brownianRunningMaximum s p ≤ a}
  have mV : MeasurableSet V := measurableSet_le (measurable_brownianRunningMaximum s) measurable_const
  have hV : G ⁻¹' V = {p | brownianRunningMaximum s p-p s ≤ a} := by
    ext p
    change brownianRunningMaximum s (G p) ≤ a ↔ _
    rw [brownianRunningMaximum_reversed]
    rfl
  let E (p : C(ℝ≥0,ℝ)) := p s
  have hE : brownianPathLaw.map E = volume.withDensity (fun z ↦ ENNReal.ofReal (heatKernel s z)) := by
    rw [(isBrownianReal_eval_brownianPathLaw.hasLaw_eval s).map_eq,gaussianReal_of_var_ne_zero _ hs.ne']
    rfl
  rw [← hV,← Measure.map_apply (measurable_reversedBrownianPath s) mV,
    (hasLaw_reversedBrownianPath s).map_eq,
    show brownianPathLaw V = _ from measure_brownianRunningMaximum_le_eq_heatInterval hs ha,
    ← show E ⁻¹' Ico (-a) a = {p | p s ∈ Ico (-a) a} from rfl,
    ← Measure.map_apply (ContinuousMap.measurable_eval s) measurableSet_Ico,hE,
    withDensity_apply _ measurableSet_Ico]

/-- The Brownian drawdown tail obeys the same fourth-moment bound as
the absolute Gaussian terminal height. -/
theorem measure_brownianDrawdown_gt_le
    {s : ℝ≥0} (hs : 0 < s) {a : ℝ} (ha : 0 < a) :
    brownianPathLaw {p | a < brownianRunningMaximum s p-p s} ≤
      ENNReal.ofReal ((s:ℝ)^2*gaussianFourthMoment/a^4) := by
  let U : Set C(ℝ≥0,ℝ) := {p | brownianRunningMaximum s p-p s ≤ a}
  let V : Set C(ℝ≥0,ℝ) := {p | p s ∈ Ico (-a) a}
  have mU : MeasurableSet U :=
    measurableSet_le ((measurable_brownianRunningMaximum s).sub (ContinuousMap.measurable_eval s)) measurable_const
  have mV : MeasurableSet V := measurableSet_Ico.preimage (ContinuousMap.measurable_eval s)
  have hEq : brownianPathLaw Uᶜ = brownianPathLaw Vᶜ := by
    rw [measure_compl mU (measure_ne_top _ _),measure_compl mV (measure_ne_top _ _),
      measure_brownianDrawdown_le_eq_endpoint_interval hs ha]
  have hSub : Vᶜ ⊆ {p : C(ℝ≥0,ℝ) | a ≤ |p s|} := by
    intro p hp
    change a ≤ |p s|
    by_contra! h
    have hw := abs_lt.mp h
    exact hp ⟨hw.1.le,hw.2⟩
  calc
    _ = brownianPathLaw Uᶜ := by
      congr 1
      ext p
      change a < brownianRunningMaximum s p-p s ↔ ¬ brownianRunningMaximum s p-p s ≤ a
      exact lt_iff_not_ge
    _ = brownianPathLaw Vᶜ := hEq
    _ ≤ _ := (measure_mono hSub).trans
      (measure_abs_ge_of_hasLaw_gaussianReal (isBrownianReal_eval_brownianPathLaw.hasLaw_eval s) ha)

/-- The chance of no fresh maximum is bounded by the old drawdown
tail and the mass of a short Gaussian interval in the future Brownian
increment. -/
theorem measure_brownianRunningMaximum_no_record_le
    (s : ℝ≥0) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    brownianPathLaw {p | brownianRunningMaximum (s+T) p = brownianRunningMaximum s p} ≤
      brownianPathLaw {p | a < brownianRunningMaximum s p-p s} +
        ENNReal.ofReal ((2*a)*heatKernel T 0) := by
  let R : Set C(ℝ≥0,ℝ) := {p | a < brownianRunningMaximum s p-p s}
  let V : Set C(ℝ≥0,ℝ) := {p | brownianRunningMaximum T p ≤ a}
  let Y := shiftedBrownianPath s
  have mV : MeasurableSet V := measurableSet_le (measurable_brownianRunningMaximum T) measurable_const
  have hSub : ∀ᵐ p ∂brownianPathLaw, p ∈ {p | brownianRunningMaximum (s+T) p =
      brownianRunningMaximum s p} → p ∈ R ∪ Y ⁻¹' V := by
    filter_upwards with p h
    by_cases hR : p ∈ R
    · exact Or.inl hR
    · right
      change brownianRunningMaximum (s+T) p = brownianRunningMaximum s p at h
      rw [brownianRunningMaximum_add] at h
      have h' := (le_max_right (brownianRunningMaximum s p) (p s+brownianRunningMaximum T (Y p))).trans_eq h
      change brownianRunningMaximum T (Y p) ≤ a
      have hA : brownianRunningMaximum s p-p s ≤ a :=
        le_of_not_gt (show ¬ a < brownianRunningMaximum s p-p s from hR)
      linarith only [h',hA]
  have hV : brownianPathLaw (Y ⁻¹' V) = brownianPathLaw V := by
    rw [← Measure.map_apply (measurable_shiftedBrownianPath s) mV, (hasLaw_shiftedBrownianPath s).map_eq]
  have hn := (measure_mono_ae hSub).trans (measure_union_le R (Y ⁻¹' V))
  rw [hV,show brownianPathLaw V = ∫⁻ z in Ico (-a) a, ENNReal.ofReal (heatKernel T z) from
    measure_brownianRunningMaximum_le_eq_heatInterval hT ha] at hn
  refine hn.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∫⁻ z in Ico (-a) a, ENNReal.ofReal (heatKernel T 0) :=
      lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (heatKernel_le_at_zero T z)
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ico,
        ← ENNReal.ofReal_mul (heatKernel_nonneg T 0)]
      congr 1
      ring

/-- The reflected Brownian gap extended constantly to negative times. -/
def brownianPitmanGapRealPath (p : C(ℝ≥0,ℝ)) : C(ℝ,ℝ) :=
  (brownianPitmanGapPath p).comp ⟨Real.toNNReal,continuous_real_toNNReal⟩

private theorem pitmanFutureMinimum_brownianPitmanGapRealPath
    (p : C(ℝ≥0,ℝ)) {v U : ℝ≥0} (hv : v ≤ U) :
    pitmanFutureMinimum (brownianPitmanGapRealPath p) U v =
      sInf (brownianPitmanGapPath p '' Icc v U) := by
  rw [pitmanFutureMinimum_eq_sInf _ (by exact_mod_cast hv)]
  congr 1
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hU : 0 ≤ u := v.coe_nonneg.trans hu.1
    lift u to ℝ≥0 using hU
    exact ⟨u,⟨by exact_mod_cast hu.1,by exact_mod_cast hu.2⟩,by
      simp only [brownianPitmanGapRealPath,ContinuousMap.comp_apply,ContinuousMap.coe_mk,Real.toNNReal_coe]⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(u:ℝ),⟨by exact_mod_cast hu.1,by exact_mod_cast hu.2⟩,by
      simp only [brownianPitmanGapRealPath,ContinuousMap.comp_apply,ContinuousMap.coe_mk,Real.toNNReal_coe]⟩

/-- A one-pair transformed clock is late only if no fresh raw record
appears before its cutoff. The right-hand side is an explicit rank-one
bound in the incoming time and the future interval length. -/
theorem measure_brownianPitmanRightmostClock_late_le
    {s T U : ℝ≥0} (hs : 0 < s) (hT : 0 < T) (hU : s+T ≤ U)
    {a : ℝ} (ha : 0 < a) :
    brownianPathLaw {p | ((s+T:ℝ≥0):ℝ) ≤
      pitmanRightmostGapClock (-brownianPitmanGapRealPath p) s U} ≤
      ENNReal.ofReal ((s:ℝ)^2*gaussianFourthMoment/a^4)+
        ENNReal.ofReal ((2*a)*heatKernel T 0) := by
  have hBound := measure_brownianRunningMaximum_no_record_le s hT ha
  refine ((measure_mono (t := {p | brownianRunningMaximum (s+T) p = brownianRunningMaximum s p}) ?_).trans
    hBound).trans (add_le_add (measure_brownianDrawdown_gt_le hs ha) le_rfl)
  intro p hp
  let R := brownianPitmanGapRealPath p
  have hsT : s ≤ s+T := le_self_add
  have hGap := pitmanFutureMinimum_lt_iff_rightmostGapClock_lt R
    (show (s:ℝ) ≤ ((s+T:ℝ≥0):ℝ) by exact_mod_cast hsT)
    (show ((s+T:ℝ≥0):ℝ) ≤ (U:ℝ) by exact_mod_cast hU)
  have hAnti : pitmanFutureMinimum R U s = pitmanFutureMinimum R U ((s+T:ℝ≥0):ℝ) := by
    apply le_antisymm
    · rw [pitmanFutureMinimum_eq_sInf _ (by exact_mod_cast (hsT.trans hU)),
        pitmanFutureMinimum_eq_sInf _ (by exact_mod_cast hU)]
      apply csInf_le_csInf (isCompact_Icc.image R.continuous).bddBelow
        ((nonempty_Icc.mpr (by exact_mod_cast hU)).image _)
      exact image_mono (Icc_subset_Icc_left (show (s:ℝ) ≤ ((s+T:ℝ≥0):ℝ) by exact_mod_cast hsT))
    · exact le_of_not_gt (fun h ↦ (not_lt_of_ge hp) (hGap.mp h))
  have hS := brownianRunningMaximum_eq_min_futurePitmanGap (hsT.trans hU) p
  have hB := brownianRunningMaximum_eq_min_futurePitmanGap hU p
  rw [← pitmanFutureMinimum_brownianPitmanGapRealPath p (hsT.trans hU)] at hS
  rw [← pitmanFutureMinimum_brownianPitmanGapRealPath p hU] at hB
  exact hB.trans ((congrArg (min (brownianRunningMaximum U p)) hAnti.symm).trans hS.symm)

end HalfSpaceKPZ.Polymer
