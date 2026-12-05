module

public import HalfSpaceKPZ.Polymer.BrownianPitmanMarkTails
public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanClockUpdate
public import HalfSpaceKPZ.Polymer.TropicalAscendingSweepInverse

/-! # The record probability in a marked Pitman fiber -/

noncomputable section
public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem exists_pitmanFutureMinimum_eq (d : C(ℝ,ℝ)) {s T : ℝ} (hsT : s ≤ T) :
    (∃ u ∈ Icc s T, d u = pitmanFutureMinimum d T s) ∧
    ∀ u ∈ Icc s T, pitmanFutureMinimum d T s ≤ d u := by
  obtain ⟨u,hu,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hsT) d.continuous.continuousOn
  have h₀ : d u = pitmanFutureMinimum d T s := by
    rw [pitmanFutureMinimum_eq_sInf d hsT]
    apply le_antisymm
    · apply le_csInf ((nonempty_Icc.mpr hsT).image _)
      rintro _ ⟨v,hv,rfl⟩
      exact hMin hv
    · exact csInf_le (isCompact_Icc.image d.continuous).bddBelow ⟨u,hu,rfl⟩
  exact ⟨⟨u,hu,h₀⟩,fun v hv ↦ h₀ ▸ hMin hv⟩

/-- The future minimum strictly increases at a cut exactly when the
rightmost minimizer is strictly before that cut. -/
theorem pitmanFutureMinimum_lt_iff_rightmostGapClock_lt
    (d : C(ℝ,ℝ)) {s b T : ℝ} (hsb : s ≤ b) (hbT : b ≤ T) :
    pitmanFutureMinimum d T s < pitmanFutureMinimum d T b ↔
      pitmanRightmostGapClock (-d) s T < b := by
  let C := pitmanRightmostGapClock (-d) s T
  have hsT := hsb.trans hbT
  have hC := isGreatest_pitmanRightmostGapClock (-d) hsT
  have hM : pitmanRunningMaximum (-d) s T = -pitmanFutureMinimum d T s := by
    obtain ⟨u,hu,he⟩ := (exists_pitmanFutureMinimum_eq d hsT).1
    have hBound := (exists_pitmanRunningMaximum_eq (-d) hsT).2 u hu
    change -d u ≤ _ at hBound
    rw [he] at hBound
    have hCM := hC.1.2
    change -d C = pitmanRunningMaximum (-d) s T at hCM
    exact le_antisymm (hCM ▸ neg_le_neg ((exists_pitmanFutureMinimum_eq d hsT).2 C hC.1.1)) hBound
  have hCV : d C = pitmanFutureMinimum d T s := by
    have h := hC.1.2
    change -d C = _ at h
    rw [hM] at h
    exact neg_injective h
  have hCB (v : ℝ) (hv : v ∈ Icc s T) (he : d v = pitmanFutureMinimum d T s) : v ≤ C := by
    apply hC.2
    refine ⟨hv,?_⟩
    change -d v = _
    rw [he,hM]
  constructor
  · intro h
    by_contra! hc
    exact h.not_ge (((exists_pitmanFutureMinimum_eq d hbT).2 C ⟨hc,hC.1.1.2⟩).trans_eq hCV)
  · intro h
    obtain ⟨v,hv,hvMin⟩ := (exists_pitmanFutureMinimum_eq d hbT).1
    have hv' : v ∈ Icc s T := ⟨hsb.trans hv.1,hv.2⟩
    have hle := ((exists_pitmanFutureMinimum_eq d hsT).2 v hv').trans_eq hvMin
    apply lt_of_le_of_ne hle
    intro he
    exact h.not_ge (hv.1.trans (hCB v hv' (hvMin.trans he.symm)))

private theorem min_lt_min_same_left_iff {m a b : ℝ} :
    min m a < min m b ↔ a < b ∧ a < m := by
  constructor
  · intro h
    have ha : a < m := by
      by_contra! ha
      exact h.not_ge ((min_le_left m b).trans_eq (min_eq_left ha).symm)
    rw [min_eq_right ha.le] at h
    exact ⟨h.trans_le (min_le_right _ _),ha⟩
  · rintro ⟨hab,ham⟩
    rw [min_eq_right ham.le]
    exact lt_min ham hab

/-- The raw record criterion is exactly a gap-clock criterion together
with a threshold on the terminal mark. -/
theorem pitmanRunningMaximum_lt_iff_rightmostGapClock_lt_and_terminalMark
    (d : C(ℝ,ℝ)) {a s b T : ℝ} (has : a ≤ s) (hsb : s ≤ b) (hbT : b ≤ T) :
    let R : C(ℝ,ℝ) := ⟨fun u ↦ 2*pitmanRunningMaximum d a u-d u,
      ((continuous_pitmanRunningMaximum d a).const_mul 2).sub d.continuous⟩
    pitmanRunningMaximum d a s < pitmanRunningMaximum d a b ↔
      pitmanRightmostGapClock (-R) s T < b ∧
        pitmanFutureMinimum R T s < pitmanRunningMaximum d a T := by
  intro R
  have hR (u : ℝ) (hau : a ≤ u) (huT : u ≤ T) :
      pitmanRunningMaximum d a u =
        min (pitmanRunningMaximum d a T) (pitmanFutureMinimum R T u) := by
    rw [pitmanFutureMinimum_eq_sInf R huT]
    exact pitmanRunningMaximum_eq_min_futureGap d hau huT
  rw [hR s has (hsb.trans hbT),hR b (has.trans hsb) hbT,min_lt_min_same_left_iff]
  exact and_congr_left fun _ ↦ pitmanFutureMinimum_lt_iff_rightmostGapClock_lt R hsb hbT

end HalfSpaceKPZ.Polymer
