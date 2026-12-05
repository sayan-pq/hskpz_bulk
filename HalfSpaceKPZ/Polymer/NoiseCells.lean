module

public import HalfSpaceKPZ.Polymer.Lattice
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The time-space cells of the discrete noises in (2.16) -/

public section

open MeasureTheory Set
open Filter
open scoped ENNReal Topology symmDiff

namespace HalfSpaceKPZ.Polymer

/-- A cell uses time as its first coordinate and displacement as its second. -/
@[expose] noncomputable def noiseCell (N : ℝ) (v z : ℤ) : Set (ℝ × ℝ) :=
  Ico ((v : ℝ) / N) (((v : ℝ) + 1) / N) ×ˢ
    Ico ((z : ℝ) / Real.sqrt N) (((z : ℝ) + 2) / Real.sqrt N)

theorem measurableSet_noiseCell (N : ℝ) (v z : ℤ) : MeasurableSet (noiseCell N v z) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- The half-open cell has Lebesgue mass `2 / (N√N)`. -/
theorem volume_noiseCell {N : ℝ} (hN : 0 < N) (v z : ℤ) :
    volume (noiseCell N v z) = ENNReal.ofReal (2 / (N * Real.sqrt N)) := by
  rw [noiseCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have ht : ((v : ℝ) + 1) / N - (v : ℝ) / N = 1 / N := by ring
  have hx : ((z : ℝ) + 2) / Real.sqrt N - (z : ℝ) / Real.sqrt N = 2 / Real.sqrt N := by ring
  rw [ht, hx, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 : ℝ) / N)]
  congr 1
  ring

private theorem scaledIco_disjoint_of_le {a b c d δ : ℝ} (hδ : 0 < δ) (h : b ≤ c) :
    Disjoint (Ico (a / δ) (b / δ)) (Ico (c / δ) (d / δ)) := by
  refine disjoint_left.2 fun _ hx hy ↦ ?_
  exact (not_lt_of_ge (le_trans (div_le_div_of_nonneg_right h hδ.le) hy.1)) hx.2

private theorem timeCell_disjoint {N : ℝ} (hN : 0 < N) {v v' : ℤ} (hne : v ≠ v') :
    Disjoint (Ico ((v : ℝ) / N) (((v : ℝ) + 1) / N))
      (Ico ((v' : ℝ) / N) (((v' : ℝ) + 1) / N)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact scaledIco_disjoint_of_le hN (by exact_mod_cast (by omega : v + 1 ≤ v'))
  · exact (scaledIco_disjoint_of_le hN (by exact_mod_cast (by omega : v' + 1 ≤ v))).symm

private theorem spaceCell_disjoint {N : ℝ} (hN : 0 < N) {v z z' : ℤ}
    (hz : Even (v - z)) (hz' : Even (v - z')) (hne : z ≠ z') :
    Disjoint (Ico ((z : ℝ) / Real.sqrt N) (((z : ℝ) + 2) / Real.sqrt N))
      (Ico ((z' : ℝ) / Real.sqrt N) (((z' : ℝ) + 2) / Real.sqrt N)) := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  obtain ⟨a, ha⟩ := hz
  obtain ⟨b, hb⟩ := hz'
  rcases lt_or_gt_of_ne hne with h | h
  · exact scaledIco_disjoint_of_le hs (by exact_mod_cast (by omega : z + 2 ≤ z'))
  · exact (scaledIco_disjoint_of_le hs (by exact_mod_cast (by omega : z' + 2 ≤ z))).symm

/-- Distinct cells in the parity lattice do not overlap, including at their shared faces. -/
theorem noiseCell_disjoint {N : ℝ} (hN : 0 < N) {p q : Site} (hpq : p ≠ q) :
    Disjoint (noiseCell N (time p) (position p)) (noiseCell N (time q) (position q)) := by
  apply disjoint_left.2
  intro x hx hy
  by_cases htime : time p = time q
  · have hspace : position p ≠ position q := by
      intro h
      apply hpq
      rw [← time_position_coordinates p, htime, h, time_position_coordinates]
    have hp : Even (time p - position p) := ⟨p.2, by simp [time, position]⟩
    have hq : Even (time p - position q) :=
      htime.symm ▸ (show Even (time q - position q) from ⟨q.2, by simp [time, position]⟩)
    exact disjoint_left.mp (spaceCell_disjoint hN hp hq hspace) hx.2 hy.2
  · exact disjoint_left.mp (timeCell_disjoint hN htime) hx.1 hy.1

/-- The cells indexed by the original polymer sites tile the entire time-space plane. -/
theorem existsUnique_mem_noiseCell {N : ℝ} (hN : 0 < N) (x : ℝ × ℝ) :
    ∃! p : Site, x ∈ noiseCell N (time p) (position p) := by
  let v : ℤ := ⌊x.1 * N⌋
  let a : ℝ := (x.2 * Real.sqrt N - (v : ℝ)) / 2
  let k : ℤ := ⌊a⌋
  let p : Site := (v + k, -k)
  have ht : time p = v := by simp [p, time]
  have hz : position p = v + 2 * k := by dsimp [p, position]; omega
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hmem : x ∈ noiseCell N (time p) (position p) := by
    rw [ht, hz, noiseCell]
    refine ⟨⟨(div_le_iff₀ hN).2 (Int.floor_le _), (lt_div_iff₀ hN).2 (Int.lt_floor_add_one _)⟩,
      ⟨(div_le_iff₀ hs).2 ?_, (lt_div_iff₀ hs).2 ?_⟩⟩
    · push_cast
      have hk : (k : ℝ) ≤ a := Int.floor_le a
      dsimp [a] at hk
      linarith
    · push_cast
      have hk : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
      dsimp [a] at hk
      linarith
  refine ⟨p, hmem, fun q hq ↦ by_contra fun hn ↦ ?_⟩
  exact disjoint_left.mp (noiseCell_disjoint hN hn) hq hmem

/-- The mesh anchor of any sequence of cells containing a fixed point converges to that
point. The estimate also covers cells whose faces contain the point. -/
theorem tendsto_noiseCell_anchor {p : ℕ → Site} {x : ℝ × ℝ}
    (hmem : ∀ᶠ N : ℕ in atTop, x ∈ noiseCell N (time (p N)) (position (p N))) :
    Tendsto (fun N : ℕ ↦ ((time (p N) : ℝ) / N, (position (p N) : ℝ) / Real.sqrt N))
      atTop (𝓝 x) := by
  have hn : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ ↦ x.1 - 1 / (N : ℝ)) atTop (𝓝 x.1) := by
    simpa using tendsto_const_nhds.sub (hn.const_div_atTop (1 : ℝ))
  have hx : Tendsto (fun N : ℕ ↦ x.2 - 2 / Real.sqrt (N : ℝ)) atTop (𝓝 x.2) := by
    simpa using tendsto_const_nhds.sub ((Real.tendsto_sqrt_atTop.comp hn).const_div_atTop (2 : ℝ))
  change Tendsto _ atTop (𝓝 (x.1, x.2))
  apply Tendsto.prodMk_nhds
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · filter_upwards [hmem] with N h
      have hupper := h.1.2
      rw [add_div] at hupper
      linarith
    · filter_upwards [hmem] with _ h using h.1.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hx tendsto_const_nhds ?_ ?_
    · filter_upwards [hmem] with N h
      have hupper := h.2.2
      rw [add_div] at hupper
      linarith
    · filter_upwards [hmem] with _ h using h.2.1

/-- Union of the cells whose lower-left corners are in the indicated time-space set. -/
noncomputable def anchoredNoiseCells (N : ℝ) (R : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ p : {p : Site // ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ R},
    noiseCell N (time p) (position p)

theorem measurableSet_anchoredNoiseCells (N : ℝ) (R : Set (ℝ × ℝ)) :
    MeasurableSet (anchoredNoiseCells N R) := by
  unfold anchoredNoiseCells
  exact MeasurableSet.iUnion fun p ↦ measurableSet_noiseCell N (time p) (position p)

theorem noiseCell_subset_anchoredNoiseCells {N : ℝ} {R : Set (ℝ × ℝ)} {p : Site}
    (hp : ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ R) :
    noiseCell N (time p) (position p) ⊆ anchoredNoiseCells N R :=
  subset_iUnion (fun p : {q : Site // ((time q : ℝ) / N, (position q : ℝ) / Real.sqrt N) ∈ R} ↦
    noiseCell N (time p) (position p)) ⟨p, hp⟩

theorem disjoint_noiseCell_anchoredNoiseCells {N : ℝ} (hN : 0 < N)
    {R : Set (ℝ × ℝ)} {p : Site}
    (hp : ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∉ R) :
    Disjoint (noiseCell N (time p) (position p)) (anchoredNoiseCells N R) := by
  rw [anchoredNoiseCells, disjoint_iUnion_right]
  intro q
  exact noiseCell_disjoint hN fun h ↦ hp (h ▸ q.property)

/-- Rectangle approximation enlarges or shrinks each coordinate by at most one cell. -/
theorem anchoredNoiseCells_rectangle_bounds {N a b c d : ℝ} (hN : 0 < N) :
    Ico (a + 1 / N) b ×ˢ Ico (c + 2 / Real.sqrt N) d ⊆
      anchoredNoiseCells N (Ico a b ×ˢ Ico c d) ∧
    anchoredNoiseCells N (Ico a b ×ˢ Ico c d) ⊆
      Ico a (b + 1 / N) ×ˢ Ico c (d + 2 / Real.sqrt N) := by
  constructor
  · intro x hx
    obtain ⟨p, hp, _⟩ := existsUnique_mem_noiseCell hN x
    have htime := hp.1.2
    have hspace := hp.2.2
    rw [add_div] at htime hspace
    have ht0 : a + 1 / N ≤ x.1 := hx.1.1
    have hs0 : c + 2 / Real.sqrt N ≤ x.2 := hx.2.1
    have hstart : ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ Ico a b ×ˢ Ico c d :=
      ⟨⟨by linarith, hp.1.1.trans_lt hx.1.2⟩, ⟨by linarith, hp.2.1.trans_lt hx.2.2⟩⟩
    exact mem_iUnion.2 ⟨⟨p, hstart⟩, hp⟩
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    have hstart := p.property
    have ht := hp.1.2
    have hs := hp.2.2
    rw [add_div] at ht hs
    exact ⟨⟨hstart.1.1.trans hp.1.1, ht.trans (add_lt_add_left hstart.1.2 _)⟩,
      ⟨hstart.2.1.trans hp.2.1, hs.trans (add_lt_add_left hstart.2.2 _)⟩⟩

private theorem volume_Ico_prod (a b c d : ℝ) :
    volume (Ico a b ×ˢ Ico c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]

private theorem tendsto_volume_rectangle_cell_bounds (a b c d : ℝ) :
    Tendsto (fun N : ℕ ↦ volume (Ico (a + 1 / N) b ×ˢ Ico (c + 2 / Real.sqrt N) d)) atTop
        (𝓝 (volume (Ico a b ×ˢ Ico c d))) ∧
    Tendsto (fun N : ℕ ↦ volume (Ico a (b + 1 / N) ×ˢ Ico c (d + 2 / Real.sqrt N))) atTop
        (𝓝 (volume (Ico a b ×ˢ Ico c d))) := by
  have hn : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := hn.const_div_atTop (1 : ℝ)
  have hx := (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop (2 : ℝ)
  have harea {a' b' c' d' : ℕ → ℝ} (ha : Tendsto a' atTop (𝓝 a)) (hb : Tendsto b' atTop (𝓝 b))
      (hc : Tendsto c' atTop (𝓝 c)) (hd : Tendsto d' atTop (𝓝 d)) :
      Tendsto (fun N ↦ volume (Ico (a' N) (b' N) ×ˢ Ico (c' N) (d' N))) atTop
        (𝓝 (volume (Ico a b ×ˢ Ico c d))) := by
    simp only [volume_Ico_prod]
    exact ENNReal.Tendsto.mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hb.sub ha))
      (Or.inr ENNReal.ofReal_ne_top) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hd.sub hc))
      (Or.inr ENNReal.ofReal_ne_top)
  have hinner := harea (a' := fun N ↦ a + 1 / N) (b' := fun _ ↦ b)
    (c' := fun N ↦ c + 2 / Real.sqrt N) (d' := fun _ ↦ d)
    (by simpa using tendsto_const_nhds.add ht) tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hx) tendsto_const_nhds
  have houter := harea (a' := fun _ ↦ a) (b' := fun N ↦ b + 1 / N)
    (c' := fun _ ↦ c) (d' := fun N ↦ d + 2 / Real.sqrt N)
    tendsto_const_nhds (by simpa using tendsto_const_nhds.add ht)
    tendsto_const_nhds (by simpa using tendsto_const_nhds.add hx)
  exact ⟨hinner, houter⟩

/-- The variance mass of the rectangle cells tends to the area of the target rectangle. -/
theorem tendsto_volume_anchoredNoiseCells (a b c d : ℝ) :
    Tendsto (fun N : ℕ ↦ volume (anchoredNoiseCells N (Ico a b ×ˢ Ico c d))) atTop
      (𝓝 (volume (Ico a b ×ˢ Ico c d))) := by
  obtain ⟨hinner, houter⟩ := tendsto_volume_rectangle_cell_bounds a b c d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinner houter ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact measure_mono (anchoredNoiseCells_rectangle_bounds (by exact_mod_cast Nat.pos_of_ne_zero (by omega))).1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact measure_mono (anchoredNoiseCells_rectangle_bounds (by exact_mod_cast Nat.pos_of_ne_zero (by omega))).2

/-- The union of anchored cells and the target rectangle differ by a set of
vanishing volume. -/
theorem tendsto_volume_symmDiff_anchoredNoiseCells (a b c d : ℝ) :
    Tendsto (fun N : ℕ ↦ volume (anchoredNoiseCells N (Ico a b ×ˢ Ico c d) ∆ (Ico a b ×ˢ Ico c d))) atTop
      (𝓝 0) := by
  let R := Ico a b ×ˢ Ico c d
  let I (N : ℕ) := Ico (a + 1 / N) b ×ˢ Ico (c + 2 / Real.sqrt N) d
  let O (N : ℕ) := Ico a (b + 1 / N) ×ˢ Ico c (d + 2 / Real.sqrt N)
  have hR : volume R ≠ ∞ := by
    rw [volume_Ico_prod]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨hI, hO⟩ := tendsto_volume_rectangle_cell_bounds a b c d
  have hlim : Tendsto (fun N ↦ volume (O N) - volume (I N)) atTop (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub hO hI (Or.inl hR)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hI', hO'⟩ := anchoredNoiseCells_rectangle_bounds (a := a) (b := b) (c := c) (d := d) hN'
  have ht : 0 ≤ 1 / (N : ℝ) := by positivity
  have hx : 0 ≤ 2 / Real.sqrt N := by positivity
  have hIR : I N ⊆ R := Set.prod_mono (Ico_subset_Ico_left (le_add_of_nonneg_right ht))
    (Ico_subset_Ico_left (le_add_of_nonneg_right hx))
  have hRO : R ⊆ O N := Set.prod_mono (Ico_subset_Ico le_rfl (le_add_of_nonneg_right ht))
    (Ico_subset_Ico le_rfl (le_add_of_nonneg_right hx))
  have hfinite : volume (I N) ≠ ∞ := ne_top_of_le_ne_top hR (measure_mono hIR)
  rw [← measure_sdiff (hIR.trans hRO)
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet hfinite]
  apply measure_mono
  intro x hx
  rcases mem_symmDiff.1 hx with ⟨hA, hnR⟩ | ⟨hR', hnA⟩
  · exact ⟨hO' hA, fun h ↦ hnR (hIR h)⟩
  · exact ⟨hRO hR', fun h ↦ hnA (hI' h)⟩

private theorem volume_anchoredNoiseCells_eq_encard {N : ℝ} (hN : 0 < N) (R : Set (ℝ × ℝ)) :
    volume (anchoredNoiseCells N R) =
      ENat.card {p : Site // ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ R} *
        ENNReal.ofReal (2 / (N * Real.sqrt N)) := by
  rw [anchoredNoiseCells, measure_iUnion]
  · simp only [volume_noiseCell hN, ENNReal.tsum_const]
  · intro p q hpq
    exact noiseCell_disjoint hN (fun he ↦ hpq (Subtype.ext he))
  · intro p
    exact measurableSet_noiseCell N (time p) (position p)

/-- A rectangle has finitely many anchor sites. Each contributes its exact cell mass to
the variance of the corresponding discrete rectangle increment. -/
theorem volume_anchoredNoiseCells_eq_card {N : ℝ} (hN : 0 < N) (a b c d : ℝ) :
    let R := Ico a b ×ˢ Ico c d
    let I := {p : Site // ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ R}
    Finite I ∧ volume (anchoredNoiseCells N R) =
      (Nat.card I : ℝ≥0∞) * ENNReal.ofReal (2 / (N * Real.sqrt N)) := by
  let R := Ico a b ×ˢ Ico c d
  let I := {p : Site // ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ R}
  have hvol : volume (anchoredNoiseCells N R) =
      ENat.card I * ENNReal.ofReal (2 / (N * Real.sqrt N)) := volume_anchoredNoiseCells_eq_encard hN R
  have hfin : Finite I := by
    by_contra h
    let : Infinite I := not_finite_iff_infinite.mp h
    have htop : volume (anchoredNoiseCells N R) = ⊤ := by
      rw [hvol, ENat.card_eq_top_of_infinite, ENat.toENNReal_top,
        ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.2 (by positivity))]
    have hcap := measure_mono (μ := volume)
      (anchoredNoiseCells_rectangle_bounds (a := a) (b := b) (c := c) (d := d) hN).2
    rw [htop, volume_Ico_prod] at hcap
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (top_le_iff.mp hcap)
  exact ⟨hfin, by simpa only [ENat.card_eq_coe_natCard, ENat.toENNReal_coe] using hvol⟩

/-- The real-valued normalized count is the variance sum of the standardized variables
whose cells are assigned to the rectangle. -/
theorem tendsto_normalized_noiseCell_count (a b c d : ℝ) :
    Tendsto (fun N : ℕ ↦
      (Nat.card {p : Site // ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈
        Ico a b ×ˢ Ico c d} : ℝ) * (2 / ((N : ℝ) * Real.sqrt N))) atTop
      (𝓝 ((volume (Ico a b ×ˢ Ico c d)).toReal)) := by
  have hfin : volume (Ico a b ×ˢ Ico c d) ≠ ⊤ := by
    rw [volume_Ico_prod]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h := (ENNReal.tendsto_toReal hfin).comp (tendsto_volume_anchoredNoiseCells a b c d)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : N ≠ 0))
  change (volume (anchoredNoiseCells N (Ico a b ×ˢ Ico c d))).toReal = _
  rw [(volume_anchoredNoiseCells_eq_card hN' a b c d).2, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)]

/-- The finite set of sites whose anchors fall in a bounded rectangle. The artificial
row with `N = 0` is empty. -/
noncomputable def rectangleNoiseSites (N : ℕ) (a b c d : ℝ) : Finset Site :=
  if hN : 0 < N then
    let S : Set Site := {p | ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ Ico a b ×ˢ Ico c d}
    let : Finite S := (volume_anchoredNoiseCells_eq_card (by exact_mod_cast hN) a b c d).1
    (Set.toFinite S).toFinset
  else ∅

theorem mem_rectangleNoiseSites {N : ℕ} (hN : 0 < N) {a b c d : ℝ} {p : Site} :
    p ∈ rectangleNoiseSites N a b c d ↔
      ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ Ico a b ×ˢ Ico c d := by
  simp [rectangleNoiseSites, hN]

theorem rectangleNoiseSites_card {N : ℕ} (hN : 0 < N) (a b c d : ℝ) :
    (rectangleNoiseSites N a b c d).card =
      Nat.card {p : Site // ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ Ico a b ×ˢ Ico c d} := by
  let S : Set Site := {p | ((time p : ℝ) / N, (position p : ℝ) / Real.sqrt N) ∈ Ico a b ×ˢ Ico c d}
  let : Finite S := (volume_anchoredNoiseCells_eq_card (by exact_mod_cast hN) a b c d).1
  let : Fintype S := Fintype.ofFinite S
  rw [rectangleNoiseSites, dite_eq_left hN]
  change (Set.toFinite S).toFinset.card = Nat.card S
  rw [Nat.card_eq_fintype_card]
  exact (Set.toFinite S).card_toFinset

/-- Disjoint rectangles use disjoint coordinates of the same triangular array. -/
theorem rectangleNoiseSites_disjoint (N : ℕ) {a b c d a' b' c' d' : ℝ}
    (h : Disjoint (Ico a b ×ˢ Ico c d) (Ico a' b' ×ˢ Ico c' d')) :
    Disjoint (rectangleNoiseSites N a b c d) (rectangleNoiseSites N a' b' c' d') := by
  by_cases hN : 0 < N
  · refine Finset.disjoint_left.2 fun _ hp hq ↦ disjoint_left.mp h
      ((mem_rectangleNoiseSites hN).mp hp) ((mem_rectangleNoiseSites hN).mp hq)
  · simp [rectangleNoiseSites, hN]

theorem rectangleNoiseSites_inter (N : ℕ) (a b c d a' b' c' d' : ℝ) :
    rectangleNoiseSites N a b c d ∩ rectangleNoiseSites N a' b' c' d' =
      rectangleNoiseSites N (max a a') (min b b') (max c c') (min d d') := by
  by_cases hN : 0 < N
  · ext p
    rw [Finset.mem_inter, mem_rectangleNoiseSites hN, mem_rectangleNoiseSites hN,
      ← Set.mem_inter_iff, Set.prod_inter_prod, Ico_inter_Ico, Ico_inter_Ico, mem_rectangleNoiseSites hN]
  · simp [rectangleNoiseSites, hN]

/-- The anchor of a cell meeting a rectangle falls in the rectangle enlarged
towards smaller times and positions by one cell width. -/
theorem mem_enlarged_rectangleNoiseSites_of_cell_inter {N : ℕ} (hN : 0 < N)
    {a b c d : ℝ} {p : Site}
    (h : (noiseCell N (time p) (position p) ∩ (Ico a b ×ˢ Ico c d)).Nonempty) :
    p ∈ rectangleNoiseSites N (a - 1 / N) b (c - 2 / Real.sqrt N) d := by
  obtain ⟨x, hx, hR⟩ := h
  have ht := hx.1.2
  have hs := hx.2.2
  rw [add_div] at ht hs
  apply (mem_rectangleNoiseSites hN).2
  exact ⟨⟨by linarith [hR.1.1], hx.1.1.trans_lt hR.1.2⟩,
    ⟨by linarith [hR.2.1], hx.2.1.trans_lt hR.2.2⟩⟩

end HalfSpaceKPZ.Polymer
