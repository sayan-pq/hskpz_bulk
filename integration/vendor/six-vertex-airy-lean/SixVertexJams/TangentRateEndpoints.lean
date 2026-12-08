import SixVertexJams.TangentRate

/-!
# Limits of the tangent branches at the arctic edge and at the wall
-/

namespace SixVertexJams.Probe

open Set Filter Spectral BoundaryTransform
open scoped Topology

noncomputable section

theorem arcticGraph_lt_one (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    arcticGraph P y < 1 :=
  (curveAtTilt_ranges P (curveTiltAtHeight_pos P hy)).2.2

theorem eventually_mem_largeDeviationDomain_edge (P : Parameters) {y : ℝ}
    (hy : y ∈ arcticHeightRange P) :
    ∀ᶠ x in 𝓝[>] arcticGraph P y, (x, y) ∈ largeDeviationDomain P := by
  have hG : ∀ᶠ x in 𝓝[>] arcticGraph P y, arcticGraph P y < x := self_mem_nhdsWithin
  have h1 : ∀ᶠ x in 𝓝[>] arcticGraph P y, x < (1 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (arcticGraph_lt_one P hy))
  exact (hG.and h1).mono fun _ hx => ⟨hy, hx.1, hx.2⟩

theorem eventually_mem_largeDeviationDomain_wall (P : Parameters) {y : ℝ}
    (hy : y ∈ arcticHeightRange P) :
    ∀ᶠ x in 𝓝[<] (1 : ℝ), (x, y) ∈ largeDeviationDomain P := by
  have hG : ∀ᶠ x in 𝓝[<] (1 : ℝ), arcticGraph P y < x :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (arcticGraph_lt_one P hy))
  have h1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < (1 : ℝ) := self_mem_nhdsWithin
  exact (hG.and h1).mono fun _ hx => ⟨hy, hx.1, hx.2⟩

theorem tendsto_leftTangentTilt_edge (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    Tendsto (fun x => leftTangentTilt P (x, y)) (𝓝[>] arcticGraph P y) (𝓝 (curveTiltAtHeight P y)) := by
  let c := curveTiltAtHeight P y
  have hc := curveTiltAtHeight_pos P hy
  have hm := tangentAtTilt_strictAntiOn_left P hy
  have hDom := eventually_mem_largeDeviationDomain_edge P hy
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d, hd, hdc⟩ := exists_between (max_lt hc ha)
    have hd0 : 0 < d := (le_max_left (0 : ℝ) a).trans_lt hd
    have hG : arcticGraph P y < tangentAtTilt P y d := by
      rw [← tangentAtTilt_curveTiltAtHeight P hy]
      exact hm ⟨hd0, hdc.le⟩ ⟨hc, le_rfl⟩ hdc
    have hNear : ∀ᶠ x in 𝓝[>] arcticGraph P y, x < tangentAtTilt P y d :=
      nhdsWithin_le_nhds (Iio_mem_nhds hG)
    filter_upwards [hDom, hNear] with x hx hxD
    obtain ⟨⟨hl, hlt⟩, hlEq⟩ := leftTangentTilt_spec P hx
    change tangentAtTilt P y (leftTangentTilt P (x, y)) = x at hlEq
    rw [← hlEq] at hxD
    have hdL := (hm.lt_iff_gt ⟨hl, hlt.le⟩ ⟨hd0, hdc.le⟩).mp hxD
    exact ((le_max_right (0 : ℝ) a).trans_lt hd).trans hdL
  · intro a ha
    exact hDom.mono fun _ hx => (leftTangentTilt_spec P hx).1.2.trans ha

theorem tendsto_rightTangentTilt_edge (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    Tendsto (fun x => rightTangentTilt P (x, y)) (𝓝[>] arcticGraph P y) (𝓝 (curveTiltAtHeight P y)) := by
  let c := curveTiltAtHeight P y
  have hm := tangentAtTilt_strictMonoOn_right P hy
  have hDom := eventually_mem_largeDeviationDomain_edge P hy
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact hDom.mono fun _ hx => ha.trans (rightTangentTilt_spec P hx).1
  · intro a ha
    have hG : arcticGraph P y < tangentAtTilt P y a := by
      rw [← tangentAtTilt_curveTiltAtHeight P hy]
      exact hm (mem_Ici.mpr (le_refl c)) ha.le ha
    have hNear : ∀ᶠ x in 𝓝[>] arcticGraph P y, x < tangentAtTilt P y a :=
      nhdsWithin_le_nhds (Iio_mem_nhds hG)
    filter_upwards [hDom, hNear] with x hx hxA
    obtain ⟨hl, hlEq⟩ := rightTangentTilt_spec P hx
    change c < rightTangentTilt P (x, y) at hl
    change tangentAtTilt P y (rightTangentTilt P (x, y)) = x at hlEq
    rw [← hlEq] at hxA
    exact (hm.lt_iff_lt hl.le ha.le).mp hxA

theorem tendsto_arcticRate_edge (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    Tendsto (fun x => arcticRate P (x, y)) (𝓝[>] arcticGraph P y) (𝓝 0) := by
  let c := curveTiltAtHeight P y
  have hc := curveTiltAtHeight_pos P hy
  have ha := tendsto_leftTangentTilt_edge P hy
  have hb := tendsto_rightTangentTilt_edge P hy
  have hΛ := (hasDerivAt_rowFreeEnergy P.weights hc).continuousAt.tendsto
  have hF := (hasDerivAt_boundaryFreeEnergyForRegime P hc).continuousAt.tendsto
  have hx : Tendsto (id : ℝ → ℝ) (𝓝[>] arcticGraph P y) (𝓝 (arcticGraph P y)) := nhdsWithin_le_nhds
  have h0 := (((hb.sub ha).mul hx).add (((hΛ.comp hb).sub (hΛ.comp ha)).const_mul y)).sub (hF.comp hb)
  simpa only [arcticRate, Function.comp_apply, id_eq, sub_self, zero_mul, mul_zero, add_zero,
    zero_sub, neg_add_cancel] using h0.add (hF.comp ha)

/-- The finite root of the tangent equation at the wall. -/
def wallTangentTilt (P : Parameters) (y : ℝ) : ℝ :=
  open Classical in
  if hy : y ∈ arcticHeightRange P then
    (existsUnique_left_tangentTilt P hy (arcticGraph_lt_one P hy)).exists.choose
  else 0

theorem wallTangentTilt_spec (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    wallTangentTilt P y ∈ Ioo 0 (curveTiltAtHeight P y) ∧ tangentAtTilt P y (wallTangentTilt P y) = 1 := by
  rw [wallTangentTilt, dif_pos hy]
  exact (existsUnique_left_tangentTilt P hy (arcticGraph_lt_one P hy)).exists.choose_spec

theorem tendsto_leftTangentTilt_wall (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    Tendsto (fun x => leftTangentTilt P (x, y)) (𝓝[<] (1 : ℝ)) (𝓝 (wallTangentTilt P y)) := by
  let a := wallTangentTilt P y
  let c := curveTiltAtHeight P y
  obtain ⟨⟨ha, hac⟩, he⟩ := wallTangentTilt_spec P hy
  have hm := tangentAtTilt_strictAntiOn_left P hy
  have hDom := eventually_mem_largeDeviationDomain_wall P hy
  apply tendsto_order.mpr
  constructor
  · intro d hd
    apply hDom.mono
    intro x hx
    obtain ⟨hl, hlEq⟩ := leftTangentTilt_spec P hx
    have h : tangentAtTilt P y (leftTangentTilt P (x, y)) < tangentAtTilt P y a := by
      rw [hlEq, he]
      exact hx.2.2
    exact hd.trans ((hm.lt_iff_gt ⟨hl.1, hl.2.le⟩ ⟨ha, hac.le⟩).mp h)
  · intro d hd
    obtain ⟨e, hae, heD⟩ := exists_between (lt_min hd hac)
    have he0 := ha.trans hae
    have hec : e < c := heD.trans_le (min_le_right _ _)
    have h1 : tangentAtTilt P y e < 1 := he ▸ hm ⟨ha, hac.le⟩ ⟨he0, hec.le⟩ hae
    have hNear : ∀ᶠ x in 𝓝[<] (1 : ℝ), tangentAtTilt P y e < x := nhdsWithin_le_nhds (Ioi_mem_nhds h1)
    filter_upwards [hDom, hNear] with x hx hxE
    obtain ⟨hl, hlEq⟩ := leftTangentTilt_spec P hx
    change tangentAtTilt P y (leftTangentTilt P (x, y)) = x at hlEq
    rw [← hlEq] at hxE
    exact ((hm.lt_iff_gt ⟨he0, hec.le⟩ ⟨hl.1, hl.2.le⟩).mp hxE).trans
      (heD.trans_le (min_le_left _ _))

theorem tendsto_rightTangentTilt_wall (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    Tendsto (fun x => rightTangentTilt P (x, y)) (𝓝[<] (1 : ℝ)) atTop := by
  have hm := tangentAtTilt_strictMonoOn_right P hy
  have hDom := eventually_mem_largeDeviationDomain_wall P hy
  apply tendsto_atTop.mpr
  intro d
  let e := max d (curveTiltAtHeight P y)
  have he : curveTiltAtHeight P y ≤ e := le_max_right _ _
  have h1 : tangentAtTilt P y e < 1 := tangentAtTilt_lt_one P hy he
  have hNear : ∀ᶠ x in 𝓝[<] (1 : ℝ), tangentAtTilt P y e < x := nhdsWithin_le_nhds (Ioi_mem_nhds h1)
  filter_upwards [hDom, hNear] with x hx hxE
  obtain ⟨hl, hlEq⟩ := rightTangentTilt_spec P hx
  change curveTiltAtHeight P y < rightTangentTilt P (x, y) at hl
  change tangentAtTilt P y (rightTangentTilt P (x, y)) = x at hlEq
  rw [← hlEq] at hxE
  exact (le_max_left _ _).trans ((hm.lt_iff_lt he hl.le).mp hxE).le

end

end SixVertexJams.Probe
