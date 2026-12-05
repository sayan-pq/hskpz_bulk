module

public import HalfSpaceKPZ.Polymer.BrownianPitmanMarkedPath
public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanInverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Tails of the Brownian Pitman mark at an observed-path threshold -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

/-- The hidden uniform mark has an explicit tail at any real threshold. -/
theorem lintegral_pitmanHiddenUniformDensity_tail (s a : ℝ) :
    (∫⁻ m in Ioi a, pitmanHiddenUniformDensity s m) =
      ENNReal.ofReal s⁻¹ * ENNReal.ofReal (s-max 0 a) := by
  have hE : Ioo 0 s ∩ Ioi a = Ioo (max 0 a) s := by
    ext m
    simp only [mem_inter_iff,mem_Ioo,mem_Ioi,max_lt_iff]
    tauto
  unfold pitmanHiddenUniformDensity
  rw [lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,hE,
    lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]

/-- The exact marked-path law gives a tail even when the threshold
is chosen as a measurable function of the entire observed path. -/
theorem brownianPitmanMarkedPathLaw_measure_tail
    {T : ℝ≥0} (hT : 0 < T) (A : Set C(Iic T,ℝ)) (hA : MeasurableSet A)
    (a : C(Iic T,ℝ) → ℝ) (ma : Measurable a) :
    brownianPitmanMarkedPathLaw T {p | p.1 ∈ A ∧ a p.1 < p.2} =
      ∫⁻ p in A, ENNReal.ofReal (p ⟨T,le_rfl⟩)⁻¹ *
        ENNReal.ofReal (p ⟨T,le_rfl⟩-max 0 (a p)) ∂brownianPitmanCompactPathLaw T := by
  let P := C(Iic T,ℝ)
  let E : Set (P × ℝ) := {p | p.1 ∈ A ∧ a p.1 < p.2}
  have mE : MeasurableSet E := (hA.preimage measurable_fst).inter
    (measurableSet_lt (ma.comp measurable_fst) measurable_snd)
  let V (p : P × ℝ) := pitmanHiddenUniformDensity (p.1 ⟨T,le_rfl⟩) p.2
  have mV : Measurable V := measurable_pitmanHiddenUniformDensity.comp
    (((ContinuousMap.measurable_eval (⟨T,le_rfl⟩ : Iic T)).comp measurable_fst).prodMk measurable_snd)
  have mI : Measurable (E.indicator V) := mV.indicator mE
  change (brownianPitmanMarkedPathLaw T) E = _
  rw [brownianPitmanMarkedPathLaw_eq_withDensity hT,withDensity_apply _ mE,← lintegral_indicator mE,
    lintegral_prod _ mI.aemeasurable,← lintegral_indicator hA]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp]
    have hRead : (fun m : ℝ ↦ E.indicator V (p,m)) =
        (Ioi (a p)).indicator (pitmanHiddenUniformDensity (p ⟨T,le_rfl⟩)) := by
      funext m
      by_cases hm : a p < m
      · rw [indicator_of_mem (show (p,m) ∈ E from ⟨hp,hm⟩),indicator_of_mem hm]
      · rw [indicator_of_notMem (show (p,m) ∉ E from fun h ↦ hm h.2),indicator_of_notMem hm]
    rw [hRead,lintegral_indicator measurableSet_Ioi,lintegral_pitmanHiddenUniformDensity_tail]
  · rw [indicator_of_notMem hp]
    have hRead : (fun m : ℝ ↦ E.indicator V (p,m)) = fun _ ↦ 0 := by
      funext m
      exact indicator_of_notMem (show (p,m) ∉ E from fun h ↦ hp h.1) V
    rw [hRead,lintegral_zero]

/-- A raw running maximum before the terminal time is the minimum of
the terminal mark and the future observed gap. -/
theorem brownianRunningMaximum_eq_min_futurePitmanGap
    {s T : ℝ≥0} (hs : s ≤ T) (p : C(ℝ≥0,ℝ)) :
    brownianRunningMaximum s p = min (brownianRunningMaximum T p)
      (sInf (brownianPitmanGapPath p '' Icc s T)) := by
  let d := p.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
  have hD (u : ℝ≥0) : d '' Icc (0:ℝ) (u:ℝ) = p '' Icc 0 u := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t.toNNReal,⟨zero_le,by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal ht.2⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨(t:ℝ),⟨t.coe_nonneg,by exact_mod_cast ht.2⟩,?_⟩
      change p ((t:ℝ).toNNReal) = p t
      simp
  have hM (u : ℝ≥0) : pitmanRunningMaximum d 0 (u:ℝ) = brownianRunningMaximum u p := by
    rw [pitmanRunningMaximum_eq_sSup d u.coe_nonneg,brownianRunningMaximum,hD]
  have hI : ((fun u : ℝ ↦ 2*pitmanRunningMaximum d 0 u-d u) '' Icc (s:ℝ) (T:ℝ)) =
      brownianPitmanGapPath p '' Icc s T := by
    have hFn (u : ℝ≥0) : 2*pitmanRunningMaximum d 0 (u:ℝ)-d (u:ℝ) = brownianPitmanGapPath p u := by
      rw [hM]
      change 2*brownianRunningMaximum u p-p ((u:ℝ).toNNReal) = brownianPitmanGap u p
      simp [brownianPitmanGap]
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hu₀ : 0 ≤ u := s.coe_nonneg.trans hu.1
      lift u to ℝ≥0 using hu₀
      exact ⟨u,⟨by exact_mod_cast hu.1,by exact_mod_cast hu.2⟩,(hFn u).symm⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(u:ℝ),⟨by exact_mod_cast hu.1,by exact_mod_cast hu.2⟩,hFn u⟩
  have h := pitmanRunningMaximum_eq_min_futureGap d s.coe_nonneg (by exact_mod_cast hs)
  change pitmanRunningMaximum d 0 (s:ℝ) = min (pitmanRunningMaximum d 0 (T:ℝ))
    (sInf ((fun u : ℝ ↦ 2*pitmanRunningMaximum d 0 u-d u) '' Icc (s:ℝ) (T:ℝ))) at h
  rwa [hM,hM,hI] at h

/-- The future minimum of the observed gap on a compact terminal window. -/
@[expose] def brownianPitmanFutureGapMinimum {T : ℝ≥0} (s : ℝ≥0) (q : C(Iic T,ℝ)) : ℝ :=
  sInf (q '' {u : Iic T | s ≤ u.val})

private theorem continuous_brownianPitmanFutureGapMinimum {T : ℝ≥0} (s : ℝ≥0) :
    Continuous (brownianPitmanFutureGapMinimum (T := T) s) := by
  have hI : Icc (0:ℝ≥0) T = Iic T := by ext t; simp
  have hC : IsCompact (Iic T : Set ℝ≥0) := hI ▸ isCompact_Icc
  let _ : CompactSpace (Iic T : Set ℝ≥0) := isCompact_iff_compactSpace.mp hC
  have hK : IsCompact {u : Iic T | s ≤ u.val} := (isClosed_le continuous_const continuous_subtypeVal).isCompact
  exact hK.continuous_sInf continuous_eval

/-- For any observable event, the joint probability of exceeding an
interior raw maximum threshold composes the future gap test and the
explicit terminal mark tail. -/
theorem measure_brownianRunningMaximum_gt_on_pitmanPath_event
    {s T : ℝ≥0} (hT : 0 < T) (hs : s ≤ T) (a : ℝ)
    (E : Set C(Iic T,ℝ)) (mE : MeasurableSet E) :
    brownianPathLaw {p | (brownianPitmanGapPath p).restrict (Iic T) ∈ E ∧
      a < brownianRunningMaximum s p} =
      ∫⁻ q in E ∩ {q | a < brownianPitmanFutureGapMinimum (T := T) s q},
        ENNReal.ofReal (q ⟨T,le_rfl⟩)⁻¹ * ENNReal.ofReal (q ⟨T,le_rfl⟩-max 0 a)
          ∂brownianPitmanCompactPathLaw T := by
  let R (p : C(ℝ≥0,ℝ)) := (brownianPitmanGapPath p).restrict (Iic T)
  let A := E ∩ {q | a < brownianPitmanFutureGapMinimum (T := T) s q}
  have mA : MeasurableSet A := mE.inter
    (measurableSet_lt measurable_const (continuous_brownianPitmanFutureGapMinimum s).measurable)
  rw [← brownianPitmanMarkedPathLaw_measure_tail hT A mA (fun _ ↦ a) measurable_const]
  let G (p : C(ℝ≥0,ℝ)) := (R p,brownianRunningMaximum T p)
  have mG : Measurable G :=
    ((ContinuousMap.continuous_restrict _).measurable.comp measurable_brownianPitmanGapPath).prodMk
      (measurable_brownianRunningMaximum T)
  have mB : MeasurableSet {p : C(Iic T,ℝ) × ℝ | p.1 ∈ A ∧ a < p.2} :=
    (mA.preimage measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  change _ = (brownianPathLaw.map G) _
  rw [Measure.map_apply mG mB]
  congr 1
  ext p
  have he : R p '' {u : Iic T | s ≤ u.val} = brownianPitmanGapPath p '' Icc s T := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.val,⟨hu,u.property⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu.2⟩,hu.1,rfl⟩
  change R p ∈ E ∧ a < brownianRunningMaximum s p ↔
      (R p ∈ E ∧ a < brownianPitmanFutureGapMinimum s (R p)) ∧ a < brownianRunningMaximum T p
  rw [brownianRunningMaximum_eq_min_futurePitmanGap hs p,lt_min_iff,brownianPitmanFutureGapMinimum,he]
  tauto

end HalfSpaceKPZ.Polymer
