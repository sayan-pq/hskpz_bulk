import AHPortCompat
import AggarwalHuang.AiryGapAtomless
import AggarwalHuang.CriticalUpperCut
import AggarwalHuang.DysonSquareRootEdgeAsymptotic

/-!
# Passing from fixed-time Dyson comparisons to the upper gap limit
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def criticalDysonScale (ε : ℝ) : ℝ :=
  if hε : 0 < ε then
    dysonSquareRootScale ε ((exists_unique_dysonSquareRootEdge hε).exists.choose)
  else Real.sqrt 2

theorem criticalDysonScale_eq {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z)
    (hEdge : dysonSquareRootPrefactor *
      squareRootEdgeIntegral dysonSquareRootCutoff z 2 = ε⁻¹) :
    criticalDysonScale ε = dysonSquareRootScale ε z := by
  have h := exists_unique_dysonSquareRootEdge hε
  rw [criticalDysonScale, dif_pos hε]
  congr 1
  exact h.unique h.exists.choose_spec ⟨hz,hEdge⟩

theorem tendsto_criticalDysonScale_right :
    Tendsto criticalDysonScale (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt 2)) := by
  obtain ⟨C,hC,hBound⟩ := exists_dysonSquareRootScale_linear
  rw [Metric.tendsto_nhds]
  intro η hη
  have hC0 : 0 < C := zero_lt_one.trans hC
  have hPos : 0 < min 1 (η/C) := lt_min zero_lt_one (div_pos hη hC0)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hPos)]
    with ε hε hε'
  have hε0 : 0 < ε := hε
  have hε1 : ε < 1 := hε'.trans_le (min_le_left _ _)
  have hεη : ε < η/C := hε'.trans_le (min_le_right _ _)
  let z := (exists_unique_dysonSquareRootEdge hε0).exists.choose
  have hz : 0 < z ∧ dysonSquareRootPrefactor *
      squareRootEdgeIntegral dysonSquareRootCutoff z 2 = ε⁻¹ :=
    (exists_unique_dysonSquareRootEdge hε0).exists.choose_spec
  rw [Real.dist_eq, criticalDysonScale_eq hε0 hz.1 hz.2]
  exact (hBound ε ⟨hε0,hε1⟩ z hz.1 hz.2).trans_lt (by
    have h := (lt_div_iff₀ hC0).mp hεη
    simpa only [mul_comm] using h)

theorem eventually_criticalDysonCut {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2))
    {δ : ℕ → ℝ} (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) (t : ℝ) :
    ∀ᶠ m in atTop,
      let s := t-ε*criticalTimeScale m
      s ∈ Icc (-criticalTimeScale m) (criticalTimeScale m) ∧
      s ∈ Ioo (-criticalRadius m (δ m)) (criticalRight m) ∧
      t ∈ Icc s (criticalRight m) := by
  have hCount : Tendsto criticalCount atTop atTop := by
    simpa [criticalCount, Function.comp_def] using!
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hTime : Tendsto criticalTimeScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hCount
  have hRight : Tendsto criticalRight atTop atTop :=
    (tendsto_pow_atTop (by decide : (20:ℕ) ≠ 0)).comp hCount
  filter_upwards [hTime.eventually_ge_atTop (2*|t|),hRight.eventually_gt_atTop t] with m hM hB
  have hPos := criticalTimeScale_pos m
  have hSl := mul_lt_mul_of_pos_right hε.2 hPos
  have hSl0 := mul_pos hε.1 hPos
  have hRad : criticalTimeScale m < criticalRadius m (δ m) := by
    apply (lt_div_iff₀ (hδ m).1).mpr
    have hlt : δ m < 1 := (hδ m).2.trans (by norm_num)
    simpa using mul_lt_mul_of_pos_left hlt hPos
  have hLower : -criticalTimeScale m ≤ t-ε*criticalTimeScale m := by
    linarith [neg_abs_le t]
  have hUpper : t-ε*criticalTimeScale m ≤ criticalTimeScale m := by
    linarith [le_abs_self t]
  exact ⟨⟨hLower,hUpper⟩,⟨(neg_lt_neg hRad).trans_le hLower,by linarith⟩,⟨by linarith,hB.le⟩⟩

/-- The upper bound of Proposition 19.3 follows from a uniform conditional
cut comparison with Dyson gaps and their fixed-time limit. The threshold
allows a vanishing shift to absorb the endpoint perturbation. -/
theorem criticalGapTail_limsup_le_of_dysonSections
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    {δ : ℕ → ℝ} (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) (hδ₀ : Tendsto δ atTop (𝓝 0))
    {L : ℕ → Ensemble} (hGeometry : ∀ᶠ m in atTop, HasCriticalBridgeGeometry m (δ m) (L m))
    (t : ℝ) {k : ℕ} (r : Fin k → ℝ)
    (hSections : ∀ ε ∈ Ioo (0:ℝ) (1/2), ∀ᶠ m in atTop, ∀ hk : k ≤ m,
      let a := -criticalRadius m (δ m)
      let b := criticalRight m
      let s := t-ε*criticalTimeScale m
      let c := criticalUnitTime a b s
      let v := criticalUnitTime s b t
      ∀ o ∈ bridgeExteriorAvoidance c unitTimeOne (normalizedFloor a b 0 m (L m)),
        exteriorRightEndpoint o = normalizedEndpoint a b 0 b m (L m) →
        HasCriticalDysonData m (δ m) (physicalCutProfile a b o) →
        let ν := segmentIndependentBridgeMeasure (1-(c:ℝ)) o
        let I := unitBridgeAvoidanceEvent (n := m+1)
          (bridgeCutWall c unitTimeOne c.property.2 (normalizedFloor a b 0 m (L m))) (fun _ => ⊤)
        0 < ν I → normalizedRestriction ν I
          (blockGapObservation (Real.sqrt 2*Real.sqrt (b-a)) v hk ⁻¹' Ici r) ≤
            airyGapLaw A k (Ici (fun j => criticalDysonScale ε/Real.sqrt 2*r j-ε)) +
              ENNReal.ofReal ε) :
    limsup (fun m => criticalGapTail m (δ m) t (L m) r) atTop ≤ airyGapLaw A k (Ici r) := by
  let rε (ε : ℝ) (j : Fin k) := criticalDysonScale ε/Real.sqrt 2*r j-ε
  let q (ε : ℝ) := airyGapLaw A k (Ici (rε ε)) + ENNReal.ofReal ε
  let p (m : ℕ) := criticalGapTail m (δ m) t (L m) r
  have hInner (ε : ℝ) (hε : ε ∈ Ioo (0:ℝ) (1/2)) : limsup p atTop ≤ q ε := by
    have hBounds : ∀ᶠ m in atTop, p m ≤ q ε+ENNReal.ofReal (δ m) := by
      filter_upwards [hGeometry, eventually_criticalDysonCut hε hδ t, hSections ε hε,
        eventually_ge_atTop k] with m hm ht hSection hk
      exact criticalGapTail_le_of_cutDyson_bound hk (hδ m).1 hm ht.1 ht.2.1 ht.2.2
        r (hSection hk)
    have hδ' : Tendsto (fun m => ENNReal.ofReal (δ m)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hδ₀
    have hT : Tendsto (fun m => q ε + ENNReal.ofReal (δ m)) atTop (𝓝 (q ε)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hδ'
    rw [← hT.limsup_eq]
    exact limsup_le_limsup hBounds
  let P : ProbabilityMeasure (Fin k → ℝ) :=
    ⟨airyGapLaw A k, Measure.isProbabilityMeasure_map (measurable_gapObservation 1 0 k).aemeasurable⟩
  have hP : ∀ j, (P : Measure (Fin k → ℝ)) {x | x j = r j} = 0 :=
    fun j => gapObservationLaw_Airy_coordinate_eq_zero hA 0 j (r j)
  have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hShift : Tendsto (fun ε => rε ε-r) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h := ((((tendsto_criticalDysonScale_right.div_const (Real.sqrt 2)).mul_const
      (r j)).sub hId).sub_const (r j))
    simpa [rε, Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)] using h
  have hTail := tendsto_upperOrthants_add_vector (μs := fun _ : ℝ => P) tendsto_const_nhds hShift hP
  have hTail' : Tendsto (fun ε => airyGapLaw A k (Ici (rε ε))) (𝓝[>] 0)
      (𝓝 (airyGapLaw A k (Ici r))) := hTail.congr (fun ε => by
    congr 2
    funext j
    change r j+(rε ε j-r j) = rε ε j
    ring)
  have hQ : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (airyGapLaw A k (Ici r))) := by
    simpa [q] using hTail'.add ((ENNReal.continuous_ofReal.tendsto 0).comp hId)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hQ
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with ε h₁ h₂
  exact hInner ε ⟨h₁,h₂⟩

end

end AggarwalHuang
