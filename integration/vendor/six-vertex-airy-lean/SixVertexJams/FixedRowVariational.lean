import SixVertexJams.TangentRateEndpoints
import SixVertexJams.TangentVariational

/-!
# The fixed-row variational formulas of Corollary 4.3
-/

namespace SixVertexJams.Probe

open Set Filter Spectral
open scoped Topology

noncomputable section

/-- The difference of the two tangent parameters, as a function of the abscissa. -/
def tangentTiltGap (P : Parameters) (y x : ℝ) : ℝ :=
  rightTangentTilt P (x, y) - leftTangentTilt P (x, y)

theorem tendsto_tangentTiltGap_edge (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    Tendsto (tangentTiltGap P y) (𝓝[>] arcticGraph P y) (𝓝 0) := by
  simpa only [sub_self, tangentTiltGap] using (tendsto_rightTangentTilt_edge P hy).sub
    (tendsto_leftTangentTilt_edge P hy)

theorem tendsto_tangentTiltGap_wall (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    Tendsto (tangentTiltGap P y) (𝓝[<] (1 : ℝ)) atTop :=
  (tendsto_rightTangentTilt_wall P hy).atTop_add (tendsto_leftTangentTilt_wall P hy).neg

theorem existsUnique_abscissa_tangentTiltGap (P : Parameters) {y k : ℝ}
    (hy : y ∈ arcticHeightRange P) (hk : 0 < k) :
    ∃! x : ℝ, x ∈ Ioo (arcticGraph P y) 1 ∧ tangentTiltGap P y x = k := by
  obtain ⟨a, ha, haK⟩ := ((eventually_mem_largeDeviationDomain_edge P hy).and
    ((tendsto_tangentTiltGap_edge P hy).eventually_lt_const hk)).exists
  have hNear : ∀ᶠ x in 𝓝[<] (1 : ℝ), a < x := nhdsWithin_le_nhds (Ioi_mem_nhds ha.2.2)
  obtain ⟨b, hb, hab, hbK⟩ := ((eventually_mem_largeDeviationDomain_wall P hy).and
    (hNear.and ((tendsto_tangentTiltGap_wall P hy).eventually_gt_atTop k))).exists
  have hC : ContinuousOn (tangentTiltGap P y) (Icc a b) := by
    intro x hx
    have hX : (x, y) ∈ largeDeviationDomain P := ⟨hy, ha.2.1.trans_le hx.1, hx.2.trans_lt hb.2.2⟩
    have hC := (analyticAt_rightTangentTilt P hX).sub (analyticAt_leftTangentTilt P hX)
    have hX' : AnalyticAt ℝ (fun t : ℝ => (t, y)) x := analyticAt_id.prod analyticAt_const
    have hA := hC.comp (f := fun t : ℝ => (t, y)) hX'
    exact hA.continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab.le hC (show k ∈ Icc _ _ from ⟨haK.le, hbK.le⟩)
  have hX : x ∈ Ioo (arcticGraph P y) 1 := ⟨ha.2.1.trans_le hx.1, hx.2.trans_lt hb.2.2⟩
  refine ⟨x, ⟨hX, he⟩, ?_⟩
  rintro w ⟨hw, hwK⟩
  exact (tangentTiltGap_strictMonoOn P hy).injOn hw hX (hwK.trans he.symm)

/-- The expression minimized over the lower tilt in (4.10). -/
def fixedRowEnergyDiff (P : Parameters) (y k u : ℝ) : ℝ :=
  boundaryFreeEnergyForRegime P (u + k) - boundaryFreeEnergyForRegime P u -
    y * (rowFreeEnergy P.weights (u + k) - rowFreeEnergy P.weights u)

theorem hasDerivAt_fixedRowEnergyDiff (P : Parameters) (y : ℝ) {k u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    HasDerivAt (fixedRowEnergyDiff P y k) (tangentAtTilt P y (u + k) - tangentAtTilt P y u) u := by
  have hAdd := (hasDerivAt_id' u).add_const k
  have hF := ((hasDerivAt_boundaryFreeEnergyForRegime P (add_pos hu hk)).comp u hAdd).sub
    (hasDerivAt_boundaryFreeEnergyForRegime P hu)
  have hΛ := ((hasDerivAt_rowFreeEnergy P.weights (add_pos hu hk)).comp u hAdd).sub
    (hasDerivAt_rowFreeEnergy P.weights hu)
  apply (hF.sub (hΛ.const_mul y)).congr_deriv
  rw [tangentAtTilt_eq_secant_add, tangentAtTilt_eq_secant_add]
  ring

/-- Opposite strict derivative signs on the two sides of the minimizing lower tilt. -/
theorem fixedRowEnergyDiff_minimum (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P)
    {k : ℝ} (hg : tangentTiltGap P z.2 z.1 = k) :
    let a := leftTangentTilt P z
    IsLeast (fixedRowEnergyDiff P z.2 k '' Ioi 0) (fixedRowEnergyDiff P z.2 k a) ∧
      (∀ u > 0, u ≠ a → fixedRowEnergyDiff P z.2 k a < fixedRowEnergyDiff P z.2 k u) := by
  let a := leftTangentTilt P z
  let b := rightTangentTilt P z
  let c := curveTiltAtHeight P z.2
  let L := tangentAtTilt P z.2
  let f := fixedRowEnergyDiff P z.2 k
  obtain ⟨⟨ha, hac⟩, hA⟩ := leftTangentTilt_spec P hz
  obtain ⟨hcb, hB⟩ := rightTangentTilt_spec P hz
  change c < b at hcb
  have hab : a < b := hac.trans hcb
  have hK : b - a = k := by simpa only [tangentTiltGap, Prod.mk.eta] using hg
  have hk : 0 < k := hK ▸ sub_pos.mpr hab
  have habK : a + k = b := by linarith only [hK]
  have hAB : L a = L b := hA.trans hB.symm
  have hLeft := tangentAtTilt_strictAntiOn_left P hz.1
  have hRight := tangentAtTilt_strictMonoOn_right P hz.1
  have hUl {u : ℝ} (hu : 0 < u) (hua : u < a) : L (u + k) < L u := by
    have hU := add_pos hu hk
    by_cases huK : u + k ≤ c
    · exact hLeft ⟨hu, hua.le.trans hac.le⟩ ⟨hU, huK⟩ (lt_add_of_pos_right _ hk)
    have huK' := (lt_of_not_ge huK).le
    have hLT : u + k < b := by rw [← habK]; exact add_lt_add_right hua _
    have h1 := hRight huK' hcb.le hLT
    have h2 : L a < L u := hLeft ⟨hu, hua.le.trans hac.le⟩ ⟨ha, hac.le⟩ hua
    rw [hAB] at h2
    exact h1.trans h2
  have hUr {u : ℝ} (hua : a < u) : L u < L (u + k) := by
    have hU := ha.trans hua
    by_cases hcu : c ≤ u
    · exact hRight hcu (hcu.trans (le_add_of_nonneg_right hk.le)) (lt_add_of_pos_right _ hk)
    have huc := (lt_of_not_ge hcu).le
    have hLT : b < u + k := by rw [← habK]; exact add_lt_add_right hua _
    have h1 : L u < L a := hLeft ⟨ha, hac.le⟩ ⟨hU, huc⟩ hua
    have h2 : L b < L (u + k) := hRight hcb.le (hcb.le.trans hLT.le) hLT
    rw [hAB] at h1
    exact h1.trans h2
  have hC : ContinuousOn f (Ioi 0) :=
    fun _ ht => (hasDerivAt_fixedRowEnergyDiff P z.2 hk ht).continuousAt.continuousWithinAt
  have hmL : StrictAntiOn f (Ioc 0 a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (hC.mono fun _ ht => ht.1)
    rw [interior_Ioc]
    intro u hu
    rw [(hasDerivAt_fixedRowEnergyDiff P z.2 hk hu.1).deriv]
    exact sub_neg.mpr (hUl hu.1 hu.2)
  have hmR : StrictMonoOn f (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (hC.mono fun _ ht => ha.trans_le ht)
    rw [interior_Ici]
    intro u hu
    rw [(hasDerivAt_fixedRowEnergyDiff P z.2 hk (ha.trans hu)).deriv]
    exact sub_pos.mpr (hUr hu)
  have hStrict (u : ℝ) (hu : 0 < u) (hne : u ≠ a) : f a < f u := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmL ⟨hu, h.le⟩ ⟨ha, le_rfl⟩ h
    · exact hmR (mem_Ici.mpr (le_refl a)) h.le h
  refine ⟨⟨⟨a, ha, rfl⟩, ?_⟩, hStrict⟩
  rintro _ ⟨u, hu, rfl⟩
  by_cases he : u = a
  · exact he ▸ le_rfl
  · exact (hStrict u hu he).le

/-- The fixed-row rate in (4.10), defined by its variational formula. -/
def fixedRowRate (P : Parameters) (y k : ℝ) : ℝ := sInf (fixedRowEnergyDiff P y k '' Ioi 0)

theorem fixedRowRate_eq_minimum (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P)
    {k : ℝ} (hg : tangentTiltGap P z.2 z.1 = k) :
    fixedRowRate P z.2 k = fixedRowEnergyDiff P z.2 k (leftTangentTilt P z) :=
  (fixedRowEnergyDiff_minimum P hz hg).1.csInf_eq

theorem arcticRate_eq_gap_mul_sub_fixedRowRate (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) {k : ℝ} (hg : tangentTiltGap P z.2 z.1 = k) :
    arcticRate P z = k * z.1 - fixedRowRate P z.2 k := by
  rw [fixedRowRate_eq_minimum P hz hg]
  have hK : rightTangentTilt P z - leftTangentTilt P z = k := by
    simpa only [tangentTiltGap, Prod.mk.eta] using hg
  have hSum : leftTangentTilt P z + k = rightTangentTilt P z := by linarith only [hK]
  rw [fixedRowEnergyDiff, hSum, arcticRate, hK]
  ring

theorem isGreatest_fixedRowDuality (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    IsGreatest ((fun k => k * z.1 - fixedRowRate P z.2 k) '' Ioi 0) (arcticRate P z) := by
  let k := tangentTiltGap P z.2 z.1
  have hK : 0 < k := sub_pos.mpr ((leftTangentTilt_spec P hz).1.2.trans (rightTangentTilt_spec P hz).1)
  refine ⟨⟨k, hK, (arcticRate_eq_gap_mul_sub_fixedRowRate P hz rfl).symm⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨x, ⟨hx, hxT⟩, _⟩ := existsUnique_abscissa_tangentTiltGap P hz.1 ht
  have hX : (x, z.2) ∈ largeDeviationDomain P := ⟨hz.1, hx.1, hx.2⟩
  let a := leftTangentTilt P (x, z.2)
  have ha : 0 < a := (leftTangentTilt_spec P hX).1.1
  change t * z.1 - fixedRowRate P z.2 t ≤ arcticRate P z
  have he : fixedRowRate P z.2 t = fixedRowEnergyDiff P z.2 t a := fixedRowRate_eq_minimum P hX hxT
  rw [he]
  have h := phase_sub_le_arcticRate P hz ha (lt_add_of_pos_right a ht)
  have hEq : t * z.1 - fixedRowEnergyDiff P z.2 t a =
    phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 a -
      phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 (a + t) := by
    simp only [phase, fixedRowEnergyDiff, rowFreeEnergy_eq_rowEnergy]
    ring
  rwa [hEq]

theorem arcticRate_eq_sSup_fixedRowDuality (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    arcticRate P z = sSup ((fun k => k * z.1 - fixedRowRate P z.2 k) '' Ioi 0) :=
  (isGreatest_fixedRowDuality P hz).csSup_eq.symm

end

end SixVertexJams.Probe
