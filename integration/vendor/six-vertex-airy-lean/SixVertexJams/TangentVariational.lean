import SixVertexJams.TangentRate

/-!
# The phase-drop variational principle
-/

namespace SixVertexJams.Probe

open Set Filter Spectral MeasureTheory
open scoped Topology Interval

noncomputable section

theorem phase_sub_le_arcticRate (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P)
    {u w : ℝ} (hu : 0 < u) (huw : u < w) :
    phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 u -
      phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 w ≤ arcticRate P z := by
  let a := leftTangentTilt P z
  let b := rightTangentTilt P z
  let f (l : ℝ) := z.1 - tangentAtTilt P z.2 l
  let g (l : ℝ) := max 0 (f l)
  let c := min u a
  let d := max w b
  obtain ⟨⟨ha, hac⟩, hA⟩ := leftTangentTilt_spec P hz
  obtain ⟨hcb, hB⟩ := rightTangentTilt_spec P hz
  have hab : a < b := hac.trans hcb
  have hca : c ≤ a := min_le_right _ _
  have hbd : b ≤ d := le_max_right _ _
  have hf : ContinuousOn f (Ioi 0) := continuousOn_const.sub (continuousOn_tangentAtTilt P z.2)
  have hg : ContinuousOn g (Ioi 0) := continuousOn_const.sup hf
  have hInt {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : IntervalIntegrable g volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hg.mono fun _ h => hs.trans_le h.1
  have hfuw : IntervalIntegrable f volume u w := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huw.le]
    exact hf.mono fun _ h => hu.trans_le h.1
  have hl : ∀ t > 0, 0 < f t ↔ t ∈ Ioo a b := fun _ ht =>
    sub_pos.trans (tangentAtTilt_lt_abscissa_iff P hz ht)
  have hZero {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (h : t ≤ a ∨ b ≤ s) :
      (∫ l in s..t, g l) = 0 := by
    rw [← intervalIntegral.integral_zero (a := s) (b := t)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro l hl'
    have hNot : l ∉ Ioo a b := by
      intro h'
      rcases h with h | h
      · exact h'.1.not_ge (hl'.2.trans h)
      · exact h'.2.not_ge (h.trans hl'.1)
    exact max_eq_left (le_of_not_gt fun h' => hNot ((hl l (hs.trans_le hl'.1)).mp h'))
  have hEqual : (∫ l in a..b, g l) = ∫ l in a..b, f l := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro l hl'
    apply max_eq_right
    rcases hl'.1.eq_or_lt with he | hal
    · subst l
      exact sub_nonneg.mpr hA.le
    rcases hl'.2.eq_or_lt with he | hlb
    · subst l
      exact sub_nonneg.mpr hB.le
    exact ((hl l (ha.trans hal)).mpr ⟨hal, hlb⟩).le
  have hc0 : 0 < c := lt_min hu ha
  have hb0 : 0 < b := ha.trans hab
  rw [phase_sub_eq_tangentArea P z hu huw.le, arcticRate_eq_tangentArea P hz]
  change (∫ l in u..w, f l) ≤ ∫ l in a..b, f l
  calc
    _ ≤ ∫ l in u..w, g l := intervalIntegral.integral_mono_on huw.le hfuw (hInt hu huw.le)
      (fun l _ => le_max_right 0 (f l))
    _ ≤ ∫ l in c..d, g l := intervalIntegral.integral_mono_interval (min_le_left _ _) huw.le
      (le_max_left _ _) (Eventually.of_forall fun l => le_max_left 0 (f l)) (hInt hc0 (hca.trans (hab.le.trans hbd)))
    _ = ∫ l in a..b, f l := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hInt hc0 (hca.trans hab.le)) (hInt hb0 hbd),
        ← intervalIntegral.integral_add_adjacent_intervals (hInt hc0 hca) (hInt ha hab.le),
        hZero hc0 hca (Or.inl le_rfl), hZero hb0 hbd (Or.inr le_rfl), zero_add, add_zero, hEqual]

def phaseDrops (P : Parameters) (z : ℝ × ℝ) : Set ℝ :=
  {v | ∃ u w : ℝ, 0 < u ∧ u < w ∧
    v = phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 u -
      phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 w}

theorem isGreatest_phaseDrops_arcticRate (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    IsGreatest (phaseDrops P z) (arcticRate P z) := by
  have hL := leftTangentTilt_spec P hz
  have hR := rightTangentTilt_spec P hz
  refine ⟨⟨leftTangentTilt P z, rightTangentTilt P z, hL.1.1, hL.1.2.trans hR.1,
    arcticRate_eq_phase_sub P z⟩, ?_⟩
  rintro _ ⟨u, w, hu, huw, rfl⟩
  exact phase_sub_le_arcticRate P hz hu huw

/-- Equation (4.9). -/
theorem arcticRate_eq_sSup_phaseDrops (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    arcticRate P z = sSup (phaseDrops P z) := (isGreatest_phaseDrops_arcticRate P hz).csSup_eq.symm

theorem tangentTiltGap_strictMonoOn (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    StrictMonoOn (fun x => rightTangentTilt P (x, y) - leftTangentTilt P (x, y)) (Ioo (arcticGraph P y) 1) := by
  intro x hx w hw hxw
  have hX : (x, y) ∈ largeDeviationDomain P := ⟨hy, hx.1, hx.2⟩
  have hW : (w, y) ∈ largeDeviationDomain P := ⟨hy, hw.1, hw.2⟩
  obtain ⟨⟨hxl, hxlt⟩, hXl⟩ := leftTangentTilt_spec P hX
  obtain ⟨⟨hwl, hwlt⟩, hWl⟩ := leftTangentTilt_spec P hW
  obtain ⟨hxr, hXr⟩ := rightTangentTilt_spec P hX
  obtain ⟨hwr, hWr⟩ := rightTangentTilt_spec P hW
  change curveTiltAtHeight P y < rightTangentTilt P (x, y) at hxr
  change curveTiltAtHeight P y < rightTangentTilt P (w, y) at hwr
  have hL : leftTangentTilt P (w, y) < leftTangentTilt P (x, y) := by
    apply ((tangentAtTilt_strictAntiOn_left P hy).lt_iff_gt ⟨hxl, hxlt.le⟩ ⟨hwl, hwlt.le⟩).mp
    rw [hXl, hWl]
    exact hxw
  have hR : rightTangentTilt P (x, y) < rightTangentTilt P (w, y) := by
    apply ((tangentAtTilt_strictMonoOn_right P hy).lt_iff_lt hxr.le hwr.le).mp
    rw [hXr, hWr]
    exact hxw
  exact sub_lt_sub hR hL

/-- The rate is strictly increasing in the column, at each fixed admissible height. -/
theorem arcticRate_strictMonoOn (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    StrictMonoOn (fun x => arcticRate P (x, y)) (Ioo (arcticGraph P y) 1) := by
  let D := Ioo (arcticGraph P y) (1 : ℝ)
  have hD (x : ℝ) (hx : x ∈ D) := hasDerivAt_arcticRate_abscissa P ⟨hy, hx.1, hx.2⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro x hx
  rw [(hD x hx).deriv]
  have h : (x, y) ∈ largeDeviationDomain P := ⟨hy, hx.1, hx.2⟩
  exact sub_pos.mpr ((leftTangentTilt_spec P h).1.2.trans (rightTangentTilt_spec P h).1)

theorem arcticRate_strictConvexOn (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    StrictConvexOn ℝ (Ioo (arcticGraph P y) 1) (fun x => arcticRate P (x, y)) := by
  let D := Ioo (arcticGraph P y) (1 : ℝ)
  have hD (x : ℝ) (hx : x ∈ D) := hasDerivAt_arcticRate_abscissa P ⟨hy, hx.1, hx.2⟩
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _)
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]
  intro x hx w hw hxw
  rw [(hD x hx).deriv, (hD w hw).deriv]
  exact tangentTiltGap_strictMonoOn P hy hx hw hxw

end

end SixVertexJams.Probe
