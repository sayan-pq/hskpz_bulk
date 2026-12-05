module

public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalPitman

/-! # A tropical Pitman pair recovered from the transformed paths and one terminal value -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- The accumulated raw maximum at an intermediate time is recovered by
the minimum of its terminal value and the future minimum of the reflected
gap. -/
theorem pitmanRunningMaximum_eq_min_futureGap (d : C(ℝ,ℝ)) {a s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) :
    let M := pitmanRunningMaximum d a
    let Q (u : ℝ) := 2*M u-d u
    M s = min (M t) (sInf (Q '' Icc s t)) := by
  intro M Q
  have hM : Continuous M := continuous_pitmanRunningMaximum d a
  have hQ : Continuous Q := (continuous_const.mul hM).sub d.continuous
  have hK : IsCompact (Q '' Icc s t) := isCompact_Icc.image hQ
  have hne : (Q '' Icc s t).Nonempty := (nonempty_Icc.mpr hst).image _
  have hle : M s ≤ sInf (Q '' Icc s t) := by
    apply le_csInf hne
    rintro _ ⟨u,hu,rfl⟩
    have hD := (exists_pitmanRunningMaximum_eq d (has.trans hu.1)).2 u
      ⟨has.trans hu.1,le_rfl⟩
    have hMu := pitmanRunningMaximum_mono d has hu.1
    change d u ≤ M u at hD
    change M s ≤ M u at hMu
    change M s ≤ 2*M u-d u
    linarith only [hD,hMu]
  apply le_antisymm (le_min (pitmanRunningMaximum_mono d has hst) hle)
  by_contra! hlt
  let e := min (M t) (sInf (Q '' Icc s t))
  let m := (M s+e)/2
  have hsm : M s < m := by dsimp [m,e]; linarith only [hlt]
  have hme : m < e := by dsimp [m,e]; linarith only [hlt]
  have hmT : m ≤ M t := hme.le.trans (min_le_left _ _)
  obtain ⟨y,hy,hMy⟩ := intermediate_value_Icc hst hM.continuousOn ⟨hsm.le,hmT⟩
  obtain ⟨z,hz,hDz⟩ := (exists_pitmanRunningMaximum_eq d (has.trans hy.1)).1
  change M y = m at hMy
  change d z = M y at hDz
  have hsz : s < z := by
    by_contra! hz'
    have hzM : d z ≤ M s := (exists_pitmanRunningMaximum_eq d has).2 z ⟨hz.1,hz'⟩
    exact hsm.not_ge ((hDz.trans hMy).symm.trans_le hzM)
  have hzM : M z = m := by
    apply le_antisymm _ _
    · exact (pitmanRunningMaximum_mono d hz.1 hz.2).trans_eq hMy
    · exact (hDz.trans hMy).symm.trans_le
        ((exists_pitmanRunningMaximum_eq d hz.1).2 z ⟨hz.1,le_rfl⟩)
  have hzQ : Q z = m := by
    change 2*M z-d z = m
    rw [hzM,hDz,hMy]
    ring
  have hInf := csInf_le hK.bddBelow (show Q z ∈ Q '' Icc s t from
    ⟨z,⟨hsz.le,hz.2.trans hy.2⟩,rfl⟩)
  rw [hzQ] at hInf
  exact hme.not_ge ((min_le_right (M t) (sInf (Q '' Icc s t))).trans hInf)

end HalfSpaceKPZ.Polymer
