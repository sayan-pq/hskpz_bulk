module

public import HalfSpaceKPZ.Polymer.BulkRectangleLimit
public import HalfSpaceKPZ.Polymer.DiscreteChaos
public import HalfSpaceKPZ.Polymer.ArrayApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Cell averages and anchoring for rectangle tests -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

namespace HalfSpaceKPZ.Polymer

/-- The average of the indicator of a rectangle on a single noise cell. -/
@[expose] noncomputable def rectangleCellAverage (N : ℕ) (a b c d : ℝ) (p : Site) : ℝ :=
  (volume (noiseCell N (time p) (position p) ∩ (Ico a b ×ˢ Ico c d))).toReal /
    (noiseCellCoefficient N) ^ 2

theorem rectangleCellAverage_eq_zero_of_not_mem_enlarged {N : ℕ} (hN : 0 < N)
    {a b c d : ℝ} {p : Site}
    (hp : p ∉ rectangleNoiseSites N (a - 1 / N) b (c - 2 / Real.sqrt N) d) :
    rectangleCellAverage N a b c d p = 0 := by
  have h : noiseCell N (time p) (position p) ∩ (Ico a b ×ˢ Ico c d) = ∅ :=
    Set.not_nonempty_iff_eq_empty.1 fun h ↦ hp (mem_enlarged_rectangleNoiseSites_of_cell_inter hN h)
  rw [rectangleCellAverage, h, measure_empty, ENNReal.toReal_zero, zero_div]

theorem sq_noiseCellCoefficient_eq_measureReal_cell {N : ℕ} (hN : 0 < N) (p : Site) :
    (noiseCellCoefficient N) ^ 2 = (volume (noiseCell N (time p) (position p))).toReal := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [noiseCellCoefficient, Real.sq_sqrt (by positivity), volume_noiseCell hN',
    ENNReal.toReal_ofReal (by positivity)]

/-- A squared cell-average coefficient error costs at most the volume of the
cell where the rectangle indicator differs from the anchor indicator. -/
theorem sq_rectangleCellAverage_sub_anchor_le {N : ℕ} (hN : 0 < N)
    (a b c d : ℝ) (p : Site) :
    (noiseCellCoefficient N *
      (rectangleCellAverage N a b c d p - if p ∈ rectangleNoiseSites N a b c d then 1 else 0)) ^ 2 ≤
        (volume (noiseCell N (time p) (position p) ∩
          (anchoredNoiseCells N (Ico a b ×ˢ Ico c d) ∆ (Ico a b ×ˢ Ico c d)))).toReal := by
  let C := noiseCell N (time p) (position p)
  let R := Ico a b ×ˢ Ico c d
  let A := anchoredNoiseCells N R
  let m := (volume C).toReal
  let r := (volume (C ∩ R)).toReal
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hC : volume C ≠ ∞ := by rw [volume_noiseCell hN']; exact ENNReal.ofReal_ne_top
  have hmass : 0 < m := by
    unfold m
    rw [volume_noiseCell hN', ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hvol : volume (C ∩ R) ≤ volume C := measure_mono inter_subset_left
  have hle : r ≤ m := ENNReal.toReal_mono hC hvol
  have h0 : 0 ≤ r / m := div_nonneg ENNReal.toReal_nonneg hmass.le
  have h1 : r / m ≤ 1 := (div_le_iff₀ hmass).2 (by simpa only [one_mul] using hle)
  simp only [mul_pow, rectangleCellAverage, sq_noiseCellCoefficient_eq_measureReal_cell hN p]
  change m * (r / m - if p ∈ rectangleNoiseSites N a b c d then 1 else 0) ^ 2 ≤
    (volume (C ∩ (A ∆ R))).toReal
  by_cases hp : p ∈ rectangleNoiseSites N a b c d
  · have hCA : C ⊆ A := noiseCell_subset_anchoredNoiseCells ((mem_rectangleNoiseSites hN).1 hp)
    have hset : C ∩ (A ∆ R) = C \ (C ∩ R) := by
      ext z
      constructor
      · rintro ⟨hz, h⟩
        rcases mem_symmDiff.1 h with h | h
        · exact ⟨hz, fun hR ↦ h.2 hR.2⟩
        · exact (h.2 (hCA hz)).elim
      · rintro ⟨hz, h⟩
        exact ⟨hz, mem_symmDiff.2 (Or.inl ⟨hCA hz, fun hR ↦ h ⟨hz, hR⟩⟩)⟩
    have hCR : MeasurableSet (C ∩ R) :=
      (measurableSet_noiseCell _ _ _).inter (measurableSet_Ico.prod measurableSet_Ico)
    rw [ite_eq_left hp, hset, measure_sdiff inter_subset_left hCR.nullMeasurableSet
      (ne_top_of_le_ne_top hC hvol), ENNReal.toReal_sub_of_le hvol hC]
    change m * (r / m - 1) ^ 2 ≤ m - r
    have hs : (r / m - 1) ^ 2 ≤ 1 - r / m := by
      rw [show (r / m - 1) ^ 2 = (1 - r / m) ^ 2 by ring, pow_two]
      exact mul_le_of_le_one_left (sub_nonneg.2 h1) (by linarith)
    calc
      _ ≤ m * (1 - r / m) := mul_le_mul_of_nonneg_left hs hmass.le
      _ = m - r := by field_simp [hmass.ne']
  · have hCA : Disjoint C A :=
      disjoint_noiseCell_anchoredNoiseCells hN' (fun h ↦ hp ((mem_rectangleNoiseSites hN).2 h))
    have hset : C ∩ (A ∆ R) = C ∩ R := by
      ext z
      constructor
      · rintro ⟨hz, h⟩
        rcases mem_symmDiff.1 h with h | h
        · exact (Set.disjoint_left.mp hCA hz h.1).elim
        · exact ⟨hz, h.1⟩
      · rintro ⟨hz, hR⟩
        exact ⟨hz, mem_symmDiff.2 (Or.inr ⟨hR, Set.disjoint_left.mp hCA hz⟩)⟩
    rw [ite_eq_right hp, sub_zero, hset]
    change m * (r / m) ^ 2 ≤ r
    calc
      _ ≤ m * (r / m) := mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_of_le_one_left h0 h1) hmass.le
      _ = r := by field_simp [hmass.ne']

/-- Disjointness of the cells lets the squared coefficient errors be summed
without a factor depending on the number of sites. -/
theorem sum_sq_rectangleCellAverage_sub_anchor_le {N : ℕ} (hN : 0 < N)
    (a b c d : ℝ) (S : Finset Site) :
    (∑ p ∈ S, (noiseCellCoefficient N *
      (rectangleCellAverage N a b c d p - if p ∈ rectangleNoiseSites N a b c d then 1 else 0)) ^ 2) ≤
        (volume (anchoredNoiseCells N (Ico a b ×ˢ Ico c d) ∆ (Ico a b ×ˢ Ico c d))).toReal := by
  let R := Ico a b ×ˢ Ico c d
  let D := anchoredNoiseCells N R ∆ R
  let C (p : Site) := noiseCell N (time p) (position p) ∩ D
  have hR : MeasurableSet R := measurableSet_Ico.prod measurableSet_Ico
  have hD : MeasurableSet D := (measurableSet_anchoredNoiseCells N R).symmDiff hR
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hfin (a b c d : ℝ) : volume (Ico a b ×ˢ Ico c d) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hDf : volume D ≠ ∞ := by
    apply measure_symmDiff_ne_top _ (hfin a b c d)
    exact ne_top_of_le_ne_top (hfin a _ c _) (measure_mono (anchoredNoiseCells_rectangle_bounds hN').2)
  have hsub (p : Site) : C p ⊆ D := inter_subset_right
  have hdisj : Set.PairwiseDisjoint (↑S : Set Site) C := by
    intro p _ q _ hpq
    exact (noiseCell_disjoint hN' hpq).mono inter_subset_left inter_subset_left
  calc
    _ ≤ ∑ p ∈ S, (volume (C p)).toReal :=
      Finset.sum_le_sum fun p _ ↦ sq_rectangleCellAverage_sub_anchor_le hN a b c d p
    _ = (volume (⋃ p ∈ S, C p)).toReal := by
      rw [measure_biUnion_finset hdisj (fun _ _ ↦ (measurableSet_noiseCell _ _ _).inter hD),
        ENNReal.toReal_sum (fun p _ ↦ ne_top_of_le_ne_top hDf (measure_mono (hsub p)))]
    _ ≤ (volume D).toReal :=
      ENNReal.toReal_mono hDf (measure_mono (iUnion₂_subset fun p _ ↦ hsub p))

/-- The order-one chaos with the manuscript's cell-average coefficients.
The enlarged rectangle includes every cell that can contribute to the sum. -/
@[expose] noncomputable def bulkRectangleCellAverageIncrement (N : ℕ) (a b c d : ℝ)
    (ω : Environment) : ℝ :=
  ∑ p ∈ rectangleNoiseSites N (a - 1 / N) b (c - 2 / Real.sqrt N) d,
    (noiseCellCoefficient N * rectangleCellAverage N a b c d p) * bulkNoise N p ω

theorem measurable_bulkRectangleCellAverageIncrement (N : ℕ) (a b c d : ℝ) :
    Measurable (bulkRectangleCellAverageIncrement N a b c d) :=
  Finset.measurable_fun_sum _ fun p _ ↦ (measurable_bulkNoise N p).const_mul _

theorem integral_sq_bulkRectangleCellAverage_sub_anchor_le {N : ℕ}
    (hN : 0 < N) (hlarge : 6 ≤ 2 * Real.sqrt (N : ℝ)) (a b c d : ℝ) :
    (∫ ω, (bulkRectangleCellAverageIncrement N a b c d ω - bulkRectangleIncrement N a b c d ω) ^ 2
        ∂environmentLaw (latticeTheta N)) ≤
      bulkNoiseVariance N *
        (volume (anchoredNoiseCells N (Ico a b ×ˢ Ico c d) ∆ (Ico a b ×ˢ Ico c d))).toReal := by
  let S := rectangleNoiseSites N (a - 1 / N) b (c - 2 / Real.sqrt N) d
  let A := rectangleNoiseSites N a b c d
  let f (p : Site) := noiseCellCoefficient N * (rectangleCellAverage N a b c d p - if p ∈ A then 1 else 0)
  have hS : A ⊆ S := by
    intro p hp
    have h := (mem_rectangleNoiseSites hN).1 hp
    have ht : 0 ≤ 1 / (N : ℝ) := by positivity
    have hx : 0 ≤ 2 / Real.sqrt N := by positivity
    exact (mem_rectangleNoiseSites hN).2
      ⟨⟨(sub_le_self a ht).trans h.1.1, h.1.2⟩, ⟨(sub_le_self c hx).trans h.2.1, h.2.2⟩⟩
  have hanchor (ω : Environment) : bulkRectangleIncrement N a b c d ω =
      ∑ p ∈ S, (noiseCellCoefficient N * (if p ∈ A then 1 else 0)) * bulkNoise N p ω := by
    rw [← Finset.sum_subset hS]
    · change (∑ p ∈ A, noiseCellCoefficient N * bulkNoise N p ω) = _
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [ite_eq_left hp, mul_one]
    · intro p _ hp
      simp only [ite_eq_right hp, mul_zero, zero_mul]
  have heq (ω : Environment) : bulkRectangleCellAverageIncrement N a b c d ω -
      bulkRectangleIncrement N a b c d ω = ∑ p ∈ S, f p * bulkNoise N p ω := by
    rw [hanchor]
    change (∑ p ∈ S, (noiseCellCoefficient N * rectangleCellAverage N a b c d p) * bulkNoise N p ω) -
      (∑ p ∈ S, (noiseCellCoefficient N * (if p ∈ A then 1 else 0)) * bulkNoise N p ω) = _
    simp only [Finset.sum_sub_distrib, f, mul_sub, sub_mul]
  simp_rw [heq]
  rw [integral_centered_weighted_sum_sq (bulkNoise N) (iIndepFun_bulkNoise N) (measurable_bulkNoise N)
    (fun p ↦ (bulkNoise_moments hlarge p).2.1) (fun p ↦ (bulkNoise_moments hlarge p).2.2.2.2.1)
    (fun p ↦ (bulkNoise_moments hlarge p).2.2.2.2.2)]
  simp_rw [(bulkNoise_moments hlarge _).2.2.1]
  rw [← Finset.sum_mul, mul_comm _ (bulkNoiseVariance N)]
  exact mul_le_mul_of_nonneg_left (sum_sq_rectangleCellAverage_sub_anchor_le hN a b c d S)
    (zero_le_one.trans (one_le_bulkNoiseVariance (by linarith)))

/-- Cell averaging makes an error that vanishes in mean square under the actual
log-gamma row laws. -/
theorem tendsto_integral_sq_bulkRectangleCellAverage_sub_anchor (a b c d : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ ω,
      (bulkRectangleCellAverageIncrement N a b c d ω - bulkRectangleIncrement N a b c d ω) ^ 2
        ∂environmentLaw (latticeTheta N)) atTop (𝓝 0) := by
  have harea := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp
    (tendsto_volume_symmDiff_anchoredNoiseCells a b c d)
  have hlim := tendsto_bulkNoiseVariance.mul harea
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    (by simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_def] using hlim)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hs.eventually_ge_atTop 3] with N hN hroot
  exact integral_sq_bulkRectangleCellAverage_sub_anchor_le hN (by linarith) a b c d

/-- The joint rectangle limit holds for the cell-average coefficients in (2.16). -/
theorem tendstoInDistribution_bulkRectangleCellAverageIncrements {J : Type*} [Fintype J]
    (a b c d : J → ℝ) :
    TendstoInDistribution
      (fun N ω ↦ WithLp.toLp 2 (fun j ↦ bulkRectangleCellAverageIncrement N (a j) (b j) (c j) (d j) ω))
      atTop (fun ω ↦ WithLp.toLp 2 (fun j ↦
        whiteNoiseIntegral (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let μ (N : ℕ) := environmentLaw (latticeTheta N)
  let A (N : ℕ) (j : J) := bulkRectangleCellAverageIncrement N (a j) (b j) (c j) (d j)
  let B (N : ℕ) (j : J) := bulkRectangleIncrement N (a j) (b j) (c j) (d j)
  let X (N : ℕ) (ω : Environment) := WithLp.toLp 2 (fun j ↦ B N j ω)
  let Y (N : ℕ) (ω : Environment) := WithLp.toLp 2 (fun j ↦ A N j ω)
  have hY (N : ℕ) : Measurable (Y N) :=
    (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
      (Measurable.of_eval fun _ ↦ measurable_bulkRectangleCellAverageIncrement N _ _ _ _)
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ N : ℕ in atTop, 6 ≤ 2 * Real.sqrt (N : ℝ) := by
    filter_upwards [hs.eventually_ge_atTop 3] with N hN
    linarith
  have hi (N : ℕ) (hN : 6 ≤ 2 * Real.sqrt (N : ℝ)) (j : J) :
      Integrable (fun ω ↦ (A N j ω - B N j ω) ^ 2) (μ N) := by
    have hA : MemLp (A N j) 2 (μ N) :=
      memLp_finsetSum _ fun p _ ↦ (memLp_bulkNoise_two hN p).const_mul _
    have hB : MemLp (B N j) 2 (μ N) :=
      memLp_finsetSum _ fun p _ ↦ (memLp_bulkNoise_two hN p).const_mul _
    exact (memLp_two_iff_integrable_sq (hA.sub hB).aestronglyMeasurable).1 (hA.sub hB)
  have heq (N : ℕ) (ω : Environment) : ‖Y N ω - X N ω‖ ^ 2 = ∑ j, (A N j ω - B N j ω) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [X, Y, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  refine tendstoInDistribution_of_integral_sq_norm_sub (X := X) (Y := Y)
    (tendstoInDistribution_bulkRectangleIncrements a b c d) (fun N ↦ (hY N).aemeasurable) ?_ ?_
  · filter_upwards [hlarge] with N hN
    simp_rw [heq]
    exact integrable_finsetSum _ (fun j _ ↦ hi N hN j)
  · have hlim := tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_integral_sq_bulkRectangleCellAverage_sub_anchor (a j) (b j) (c j) (d j)
    simp only [Finset.sum_const_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hlarge] with N hN
    simp_rw [heq]
    exact (integral_finsetSum _ (fun j _ ↦ hi N hN j)).symm

end HalfSpaceKPZ.Polymer
