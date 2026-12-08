import SixVertexJams.GeometricLPPExitMaximumLaw
import SixVertexJams.GeometricLPPBulkOneTime
import SixVertexJams.GeometricLPPBulkGapComparison
import SixVertexJams.GeometricRoundedMeshUpperComparison
import SixVertexJams.WeakMeshSandwich
import SixVertexJams.WeakSequenceTightness

/-!
# The compact and full Airy–Brownian variational limits
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory LineEnsemble Probe Brownian
open scoped ENNReal NNReal Topology

noncomputable section

local instance (j : ℕ) : Nonempty (RoundedMeshLabel j) :=
  ⟨Sum.inr ⟨0, roundedMeshCount_pos j⟩⟩

private theorem compactExitMaximumLaw_isTight {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    (r : ℝ) {T : ℝ} (hT : 0 < T) :
    IsTightMeasureSet (range fun n => (compactExitMaximumLaw q hq h₁ r T n : Measure ℝ)) := by
  have hFull := criticalDiagonalHeightLaw_isTight_of_oneTimeBulkExitLimit hq h₁
    (HasOneTimeBulkExitLimit.of_bandComparison hA hq h₁ hGap (hd := diagonalBulkParameter_lt_one h₁))
    (-r) 0
  have hSmall := isTightMeasureSet_of_weak (tendsto_roundedLowerMeshLaw_of_bandComparison hA hq h₁ hGap r hT 0)
  apply isTightMeasureSet_of_eventual_real_tails
  · intro ε hε
    obtain ⟨K,hK,hKμ⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hFull ε hε
    obtain ⟨R,hR⟩ := hK.bddAbove
    refine ⟨R,Eventually.of_forall fun n => ?_⟩
    change (Measure.map (compactExitMaximum q T) _) (Ioi R) ≤ ε
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
    refine (measure_mono (t := squareExitMaximum q ⁻¹' Ioi R) ?_).trans ?_
    · exact fun x hx => (show R < compactExitMaximum q T x from hx).trans_le
        (compactExitMaximum_le_square q T x)
    · have hEq := criticalDiagonalHeightLaw_succ_eq_exitMaximumLaw q hq h₁ (-r) 0 n
      rw [← Measure.map_apply (measurable_of_countable (squareExitMaximum q)) measurableSet_Ioi,
        ← hEq]
      exact (measure_mono (t := Kᶜ) (fun x hx hxK => (not_lt_of_ge (hR hxK)) hx)).trans
        (hKμ _ (mem_range_self (n+1)))
  · intro ε hε
    obtain ⟨K,hK,hKμ⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hSmall ε hε
    obtain ⟨R,hR⟩ := hK.bddBelow
    refine ⟨R,?_⟩
    filter_upwards [eventually_roundedLowerMesh_le_compact hq h₁ hT 0] with n hn
    change (Measure.map (compactExitMaximum q T) _) (Iio R) ≤ ε
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Iio]
    let L (x : Rectangle (n+1) (n+1)) := Finset.univ.sup' Finset.univ_nonempty
      (fun i : RoundedMeshLabel 0 => centeredExitScore q x (roundedMeshOldTarget q T 0 n i))
    refine (measure_mono (t := L ⁻¹' Iio R) (fun x hx => (hn x).trans_lt hx)).trans ?_
    have hEq := criticalRectangleLaw_map_roundedLowerMesh q hq h₁ r T 0 n
    change Measure.map L _ = _ at hEq
    rw [← Measure.map_apply (measurable_of_countable L) measurableSet_Iio, hEq]
    exact (measure_mono (t := Kᶜ) (fun x hx hxK => (not_lt_of_ge (hR hxK)) hx)).trans
      (hKμ _ (mem_range_self n))

/-- The maximum of all exits in a compact window converges to the
continuous Airy–Brownian maximum on that window. -/
theorem tendsto_compactExitMaximumLaw_of_bandComparison {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    (r : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (compactExitMaximumLaw q hq h₁ r T) atTop
      (𝓝 (Airy.brownianVariationalWindowLaw A r hT.le)) := by
  let F := roundedMeshWindowPoints hT
  let hF := roundedMeshWindowPoints_nonempty hT
  let lower (j : ℕ) := Airy.brownianVariationalWindowMeshLaw A r T 1 1 (F j) (hF j)
  let upper (j : ℕ) := Airy.brownianVariationalWindowMeshLaw A r T
    (roundedMeshAmplitude j) (roundedMeshTimeScale j) (F j) (hF j)
  have h₀ := Airy.tendsto_brownianVariationalWindowMeshLaw A r hT.le F hF
    (roundedMeshWindowPoints_mono hT) (roundedMeshWindowPoints_dense hT)
  have hLow := h₀ (fun _ => 1) (fun _ => 1) tendsto_const_nhds tendsto_const_nhds
  have hUp := h₀ roundedMeshAmplitude roundedMeshTimeScale tendsto_roundedMeshAmplitude tendsto_roundedMeshTimeScale
  refine tendsto_probabilityMeasure_of_weak_mesh_sandwich
    (compactExitMaximumLaw_isTight hA hq h₁ hGap r hT)
    (roundedLowerMeshLaw q hq h₁ r T) (roundedUpperMeshLaw q hq h₁ r T)
    lower upper hLow hUp
    (tendsto_roundedLowerMeshLaw_of_bandComparison hA hq h₁ hGap r hT)
    (tendsto_roundedUpperMeshLaw_of_bandComparison hA hq h₁ hGap r hT) ?_ ?_
  · intro j z
    filter_upwards [eventually_roundedLowerMesh_le_compact hq h₁ hT j] with n hn
    let L (x : Rectangle (n+1) (n+1)) := Finset.univ.sup' Finset.univ_nonempty
      (fun i : RoundedMeshLabel j => centeredExitScore q x (roundedMeshOldTarget q T j n i))
    have hEq := criticalRectangleLaw_map_roundedLowerMesh q hq h₁ r T j n
    change Measure.map L _ = _ at hEq
    change (roundedLowerMeshLaw q hq h₁ r T j n : Measure ℝ) _ ≤
      (Measure.map (compactExitMaximum q T) _) _
    rw [← hEq, Measure.map_apply (measurable_of_countable L) measurableSet_Ioi,
      Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
    exact measure_mono (fun x hx => (show z < L x from hx).trans_le (hn x))
  · intro a b hab ε hε
    have hWeak := HasOneTimeBulkExitLimit.of_bandComparison hA hq h₁ hGap
      (hd := diagonalBulkParameter_lt_one h₁)
    have h := eventually_measure_compactExitUpper_le_roundedMeshEnlarged hq h₁ hWeak (-r) 0 hT hab
      (ENNReal.coe_pos.mpr hε)
    filter_upwards [h] with j hj
    filter_upwards [hj,eventually_windowExitSet_nonempty hq h₁ hT] with n hn hN
    have hEq := criticalRectangleLaw_prod_map_roundedUpperMesh q hq h₁ r T j n
    change Measure.map (roundedMeshEnlargedMaximum q T j n) _ = _ at hEq
    change (Measure.map (compactExitMaximum q T) _) (Ioi b) ≤ (roundedUpperMeshLaw q hq h₁ r T j n : Measure ℝ) _ + _
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi,
      compactExitMaximum_Ioi q T b hN, ← hEq,
      Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
    exact hn

set_option maxHeartbeats 1500000 in
/-- The critical geometric height converges to the unrestricted
Baik–Rains variational law used in the Rains identity. -/
theorem tendsto_criticalDiagonalHeightLaw_of_bandComparison {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (criticalDiagonalHeightLaw q hq h₁ (-r) 0) atTop
      (𝓝 (Airy.brownianVariationalLaw A r)) := by
  apply tendsto_of_size_succ (f := criticalDiagonalHeightLaw q hq h₁ (-r) 0)
  have hWeak := HasOneTimeBulkExitLimit.of_bandComparison hA hq h₁ hGap
      (hd := diagonalBulkParameter_lt_one h₁)
  have hTight := criticalDiagonalHeightLaw_isTight_of_oneTimeBulkExitLimit hq h₁ hWeak (-r) 0
  have hT' : IsTightMeasureSet (range fun n =>
      (criticalDiagonalHeightLaw q hq h₁ (-r) 0 (n+1) : Measure ℝ)) :=
    hTight.subset (by rintro _ ⟨n,rfl⟩; exact mem_range_self (n+1))
  let μ (j : ℕ) := Airy.brownianVariationalWindowLaw A r (T := (j+1 : ℕ)) (Nat.cast_nonneg _)
  let ν (j : ℕ) := compactExitMaximumLaw q hq h₁ r (j+1)
  have hμ : Tendsto μ atTop (𝓝 (Airy.brownianVariationalLaw A r)) :=
    (Airy.tendsto_brownianVariationalWindowLaw hA hr).comp (tendsto_add_atTop_nat 1)
  have hν (j : ℕ) : Tendsto (ν j) atTop (𝓝 (μ j)) := by
    simpa only [ν, μ, Nat.cast_add, Nat.cast_one] using
      tendsto_compactExitMaximumLaw_of_bandComparison hA hq h₁ hGap r (T := (j+1:ℝ)) (by positivity)
  refine tendsto_probabilityMeasure_of_weak_mesh_sandwich hT' ν ν μ μ hμ hμ hν hν ?_ ?_
  · intro j z
    exact Eventually.of_forall fun n => by
      rw [criticalDiagonalHeightLaw_succ_eq_exitMaximumLaw]
      change (Measure.map (compactExitMaximum q (j+1)) _) _ ≤ _
      rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi,
        Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
      exact measure_mono (fun x hx => (show z < compactExitMaximum q (j+1) x from hx).trans_le
        (compactExitMaximum_le_square q (j+1) x))
  · intro a b hab ε hε
    obtain ⟨T,hT,hE⟩ := criticalRectangleLaw_exterior_small_of_oneTimeBulkExitLimit
      hq h₁ hWeak (-r) 0 b ε (ENNReal.coe_pos.mpr hε)
    have hJ : ∀ᶠ j : ℕ in atTop, T ≤ (j+1:ℝ) :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually_ge_atTop T
    filter_upwards [hJ] with j hj
    filter_upwards [hE,eventually_windowExitSet_nonempty hq h₁ (hT.trans_le hj)] with n hn hN
    rw [criticalDiagonalHeightLaw_succ_eq_exitMaximumLaw]
    change (Measure.map (squareExitMaximum q) _) _ ≤
      (Measure.map (compactExitMaximum q (j+1)) _) _ + _
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi,
      Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
    refine (measure_mono (squareExitMaximum_Ioi_subset q (j+1) b hN)).trans
      ((measure_union_le _ _).trans (add_le_add (measure_mono ?_) ((measure_mono ?_).trans hn)))
    · exact fun x hx => hab.trans (show b < compactExitMaximum q (j+1) x from hx)
    · rintro x ⟨a,ha,hs⟩
      exact ⟨a,hj.trans ha,hs⟩

/-- The finite Rains identity evaluates the paper's Brownian probe
moment once the geometric last-passage limits are in place. -/
theorem lintegral_stationaryAiryProbe_eq_one_of_bandComparison
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (hGap : BulkGapBandComparison q h₁)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
      ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) = 1 := by
  apply lintegral_stationaryAiryProbe_eq_one_of_geometric_limits hA hq h₁ hr
  · exact tendsto_criticalDiagonalHeightLaw_of_bandComparison hA hq h₁ hGap hr
  · exact criticalDiagonalHeightLaw_tilted_upper_of_oneTimeBulkExitLimit hq h₁
      (HasOneTimeBulkExitLimit.of_bandComparison hA hq h₁ hGap
        (hd := diagonalBulkParameter_lt_one h₁)) r

theorem tendsto_criticalDiagonalHeightLaw {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) {r : ℝ} (hr : 0 < r) :
    Tendsto (criticalDiagonalHeightLaw q hq h₁ (-r) 0) atTop
      (𝓝 (Airy.brownianVariationalLaw A r)) :=
  tendsto_criticalDiagonalHeightLaw_of_bandComparison hA hq h₁ (bulkGapBandComparison hq h₁) hr

theorem lintegral_stationaryAiryProbe_eq_one {A : ProbabilityMeasure Ensemble}
    (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {q : ℝ} (hq : 0 < q) (h₁ : q < 1) {r : ℝ} (hr : 0 < r) :
    (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
      ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) = 1 :=
  lintegral_stationaryAiryProbe_eq_one_of_bandComparison hA hq h₁ (bulkGapBandComparison hq h₁) hr

end

end SixVertexJams.GeometricLPP
