import SixVertexJams.BrownianTouching
import SixVertexJams.ProductCoordinateSplit

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable section

theorem measurableSet_brownianApprox_cauchy :
    MeasurableSet {ω : NoiseSpace | CauchySeq (fun n => brownianApprox n ω)} := by
  classical
  let E (k N p q : ℕ) : Set NoiseSpace :=
    if N ≤ p ∧ N ≤ q then
      {ω | dist (brownianApprox p ω) (brownianApprox q ω) < 1 / (k + 1 : ℝ)}
    else Set.univ
  have hE (k N p q : ℕ) : MeasurableSet (E k N p q) := by
    unfold E
    split_ifs
    · exact measurableSet_lt ((measurable_brownianApprox p).dist (measurable_brownianApprox q))
        measurable_const
    · exact MeasurableSet.univ
  have hEq : {ω : NoiseSpace | CauchySeq (fun n => brownianApprox n ω)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ p : ℕ, ⋂ q : ℕ, E k N p q := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h (1 / (k + 1 : ℝ)) (by positivity)
      refine ⟨N, fun p q => ?_⟩
      by_cases hp : N ≤ p ∧ N ≤ q
      · simpa only [E, if_pos hp, mem_setOf_eq] using hN p hp.1 q hp.2
      · simp [E, hp]
    · intro h
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun p hp q hq => ?_⟩
      have hh : dist (brownianApprox p ω) (brownianApprox q ω) < 1 / (k + 1 : ℝ) := by
        have hBoth : N ≤ p ∧ N ≤ q := ⟨hp, hq⟩
        simpa only [E, if_pos hBoth, mem_setOf_eq] using hN p q
      exact hh.trans hk
  rw [hEq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => hE k N p q

private theorem brownianUnitSample_tendsto {ω : NoiseSpace}
    (hω : CauchySeq (fun n => brownianApprox n ω)) :
    Tendsto (fun n => brownianApprox n ω) atTop (𝓝 (brownianUnitSample ω)) := by
  rw [brownianUnitSample, dif_pos hω]
  exact (cauchySeq_tendsto_of_complete hω).choose_spec

theorem measurable_brownianUnitSample : Measurable brownianUnitSample := by
  classical
  let C := {ω : NoiseSpace | CauchySeq (fun n => brownianApprox n ω)}
  let F (n : ℕ) := C.piecewise (brownianApprox n) (fun _ => 0)
  apply measurable_of_tendsto_metrizable (f := F)
  · intro n
    exact (measurable_brownianApprox n).piecewise measurableSet_brownianApprox_cauchy measurable_const
  · apply tendsto_pi_nhds.mpr
    intro ω
    by_cases hω : ω ∈ C
    · simpa only [F, Set.piecewise_eq_of_mem C _ _ hω] using brownianUnitSample_tendsto hω
    · have hNo : ¬ CauchySeq (fun n => brownianApprox n ω) := hω
      simp only [F, Set.piecewise_eq_of_notMem C _ _ hω, brownianUnitSample, dif_neg hNo]
      exact tendsto_const_nhds

/-- The first independent dyadic midpoint Gaussian. -/
def midpointIndex : NoiseIndex := freshIndex 0 0

/-- Its normalized tent, zero at the two endpoints. -/
def midpointTent : UnitPath :=
  ⟨fun t => dyadicTent (t : ℝ) / 2, by
    unfold dyadicTent clipUnit
    fun_prop⟩

@[simp] theorem midpointTent_zero : midpointTent unitTimeZero = 0 := by
  simp [midpointTent, dyadicTent, clipUnit, unitTimeZero]

@[simp] theorem midpointTent_one : midpointTent unitTimeOne = 0 := by
  norm_num [midpointTent, dyadicTent, clipUnit, unitTimeOne]

theorem midpointTent_pos (t : UnitTime) (h₀ : t ≠ unitTimeZero) (h₁ : t ≠ unitTimeOne) :
    0 < midpointTent t := by
  have ht₀ : 0 < (t : ℝ) :=
    lt_of_le_of_ne t.property.1 (fun h => h₀ (Subtype.ext h.symm))
  have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => h₁ (Subtype.ext h))
  change 0 < (clipUnit (2 * (t : ℝ)) - clipUnit (2 * (t : ℝ) - 1)) / 2
  apply div_pos _ (by norm_num)
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [clipUnit_of_unit (by positivity) (by linarith only [ht]),
      clipUnit_of_nonpos (by linarith only [ht])]
    linarith only [ht₀]
  · rw [clipUnit_of_one_le (by linarith only [lt_of_not_ge ht]),
      clipUnit_of_unit (by linarith only [lt_of_not_ge ht]) (by linarith only [ht₁])]
    linarith only [ht₁]

abbrev MidpointRest := {j : NoiseIndex // j ≠ midpointIndex} → ℝ

def midpointRestMeasure : Measure MidpointRest :=
  Measure.infinitePi (fun _ : {j : NoiseIndex // j ≠ midpointIndex} => gaussianReal 0 1)

instance : IsProbabilityMeasure midpointRestMeasure := by
  unfold midpointRestMeasure
  infer_instance

private theorem midpoint_insert_measure :
    ((midpointRestMeasure).prod (gaussianReal 0 1)).map (insertProductCoordinate midpointIndex) =
      normalProduct :=
  infinitePi_insertProductCoordinate (gaussianReal 0 1) midpointIndex

private theorem brownianApprox_insert_midpoint (ω : MidpointRest) (z : ℝ) (n : ℕ) :
    brownianApprox (n + 1) (insertProductCoordinate midpointIndex (ω, z)) =
      brownianApprox (n + 1) (insertProductCoordinate midpointIndex (ω, 0)) + z • midpointTent := by
  induction n with
  | zero =>
    apply ContinuousMap.ext
    intro t
    let f₁ := insertProductCoordinate midpointIndex (ω, z)
    let f₀ := insertProductCoordinate midpointIndex (ω, 0)
    have hbase : brownianApprox 0 f₁ t = brownianApprox 0 f₀ t := by
      rw [brownianApprox_apply, brownianApprox_apply]
      simp [incrementCombination, dyadicIncrement, f₁, f₀, insertProductCoordinate, midpointIndex, freshIndex]
    have hS₁ := brownianApprox_succ_sub 0 f₁ t
    have hS₀ := brownianApprox_succ_sub 0 f₀ t
    have hSingle (z : Fin (2 ^ 0) → ℝ) : ∑ j, z j = z 0 := by
      apply Finset.sum_eq_single_of_mem (0 : Fin (2 ^ 0)) (Finset.mem_univ _)
      intro j _ hj
      have hh : j = 0 := Fin.ext (by have hj' := j.isLt; norm_num at hj' ⊢)
      exact False.elim (hj hh)
    rw [hSingle] at hS₁ hS₀
    simp only [pow_zero, one_mul, Fin.val_zero, Nat.cast_zero, sub_zero,
      splitAmplitude, dyadicVariance, Real.sqrt_one] at hS₁ hS₀
    change brownianApprox 1 f₁ t = brownianApprox 1 f₀ t + z * midpointTent t
    have hz : f₁ (freshIndex 0 0) = z := dif_pos rfl
    have hz₀ : f₀ (freshIndex 0 0) = 0 := dif_pos rfl
    rw [hz] at hS₁
    rw [hz₀, mul_zero] at hS₀
    change brownianApprox 1 f₁ t = brownianApprox 1 f₀ t + z * (dyadicTent (t : ℝ) / 2)
    linarith only [hbase, hS₁, hS₀]
  | succ n ih =>
    apply ContinuousMap.ext
    intro t
    let f₁ := insertProductCoordinate midpointIndex (ω, z)
    let f₀ := insertProductCoordinate midpointIndex (ω, 0)
    have hSame (j : Fin (2 ^ (n + 1))) : f₁ (freshIndex (n + 1) j) = f₀ (freshIndex (n + 1) j) := by
      have hne : freshIndex (n + 1) j ≠ midpointIndex := by
        intro h
        have hh := congrArg noiseDepth h
        change n + 1 + 1 = 1 at hh
        omega
      simp [f₁, f₀, insertProductCoordinate, hne]
    have ha := brownianApprox_succ_sub (n + 1) f₁ t
    have hb := brownianApprox_succ_sub (n + 1) f₀ t
    simp_rw [hSame] at ha
    have hc := (ha.trans hb.symm)
    have hI := congrArg (fun f : UnitPath => f t) ih
    change brownianApprox (n + 1) f₁ t = brownianApprox (n + 1) f₀ t + z * midpointTent t at hI
    change brownianApprox (n + 1 + 1) f₁ t = brownianApprox (n + 1 + 1) f₀ t + z * midpointTent t
    linarith only [hc, hI]

theorem brownianUnitSample_insert_midpoint (ω : MidpointRest) (z : ℝ)
    (hC : CauchySeq (fun n => brownianApprox n (insertProductCoordinate midpointIndex (ω, z)))) :
    brownianUnitSample (insertProductCoordinate midpointIndex (ω, z)) =
      brownianUnitSample (insertProductCoordinate midpointIndex (ω, 0)) + z • midpointTent := by
  let f₁ := insertProductCoordinate midpointIndex (ω, z)
  let f₀ := insertProductCoordinate midpointIndex (ω, 0)
  have hT₁ := brownianUnitSample_tendsto hC
  have hT₀ : Tendsto (fun n => brownianApprox n f₀) atTop
      (𝓝 (brownianUnitSample f₁ - z • midpointTent)) := by
    apply (hT₁.sub tendsto_const_nhds).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, brownianApprox_insert_midpoint, add_sub_cancel_right]
  have hh := tendsto_nhds_unique hT₀ (brownianUnitSample_tendsto hT₀.cauchySeq)
  exact eq_add_of_sub_eq hh

private theorem bridgeFromBrownian_add_midpoint (f : UnitPath) (z : ℝ) :
    bridgeFromBrownian (f + z • midpointTent) = bridgeFromBrownian f + z • midpointTent := by
  apply ContinuousMap.ext
  intro t
  rw [bridgeFromBrownian_apply]
  simp only [ContinuousMap.add_apply, bridgeFromBrownian_apply, ContinuousMap.smul_apply, midpointTent_one,
    smul_eq_mul, mul_zero, add_zero]
  ring

/-- A standard affine Brownian bridge has zero probability of a contact with
a deterministic continuous lower wall when both endpoints are strictly above it. -/
theorem brownianUnitBridgeFromTo_measure_touchesAbove (x y : ℝ) (wall : UnitPath)
    (hx : wall unitTimeZero < x) (hy : wall unitTimeOne < y) :
    brownianUnitBridgeFromTo x y (touchesAbove wall) = 0 := by
  let ν := gaussianReal 0 1
  let μ := midpointRestMeasure
  let join := insertProductCoordinate (X := ℝ) midpointIndex
  let f (r : MidpointRest) := bridgeFromBrownian (brownianUnitSample (join (r, 0))) + unitChord x y
  have hJoin : Measurable join := measurable_insertProductCoordinate _
  have hF : Measurable f := ((continuous_bridgeFromBrownian.add continuous_const).measurable.comp
    measurable_brownianUnitSample).comp (hJoin.comp (measurable_id.prodMk measurable_const))
  have hFEnd : ∀ᵐ r ∂μ, wall unitTimeZero < f r unitTimeZero ∧ wall unitTimeOne < f r unitTimeOne := by
    apply Eventually.of_forall
    intro r
    have h0 := brownianUnitSample_zero (join (r, 0))
    change wall unitTimeZero < (bridgeFromBrownian (brownianUnitSample (join (r, 0))) + unitChord x y) unitTimeZero ∧
      wall unitTimeOne < (bridgeFromBrownian (brownianUnitSample (join (r, 0))) + unitChord x y) unitTimeOne
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, bridgeFromBrownian_apply, bridgeFromBrownian_apply,
      unitChord_apply, unitChord_apply, h0]
    simpa [unitTimeZero, unitTimeOne] using And.intro hx hy
  have hCu : ∀ᵐ p ∂(μ.prod ν), CauchySeq (fun n => brownianApprox n (join p)) := by
    apply (ae_map_iff hJoin.aemeasurable measurableSet_brownianApprox_cauchy).mp
    change ∀ᵐ ω ∂(μ.prod ν).map join, CauchySeq (fun n => brownianApprox n ω)
    rw [midpoint_insert_measure]
    exact ae_cauchySeq_brownianApprox
  have hMeas1 : Measurable (fun g : UnitPath => g + unitChord x y) :=
    (continuous_id.add continuous_const).measurable
  have hTouch := measurableSet_touchesAbove wall
  unfold brownianUnitBridgeFromTo brownianUnitBridgeMeasure brownianUnitMeasure
  rw [Measure.map_apply hMeas1 hTouch, Measure.map_apply continuous_bridgeFromBrownian.measurable (hMeas1 hTouch),
    Measure.map_apply measurable_brownianUnitSample (continuous_bridgeFromBrownian.measurable (hMeas1 hTouch)),
    ← midpoint_insert_measure, Measure.map_apply hJoin
      (measurable_brownianUnitSample (continuous_bridgeFromBrownian.measurable (hMeas1 hTouch)))]
  change (μ.prod ν) {p | bridgeFromBrownian (brownianUnitSample (join p)) + unitChord x y ∈ touchesAbove wall} = 0
  have hCong :
      {p : MidpointRest × ℝ | bridgeFromBrownian (brownianUnitSample (join p)) + unitChord x y ∈ touchesAbove wall}
        =ᵐ[μ.prod ν] {p : MidpointRest × ℝ | f p.1 + p.2 • midpointTent ∈ touchesAbove wall} := by
    filter_upwards [hCu] with p hp
    change (bridgeFromBrownian (brownianUnitSample (join p)) + unitChord x y ∈ touchesAbove wall) ↔
      (f p.1 + p.2 • midpointTent ∈ touchesAbove wall)
    rw [show brownianUnitSample (join p) =
        brownianUnitSample (join (p.1, 0)) + p.2 • midpointTent from
        brownianUnitSample_insert_midpoint p.1 p.2 hp, bridgeFromBrownian_add_midpoint]
    simp [f, add_left_comm, add_comm]
  rw [measure_congr hCong]
  letI : NullSingletonClass ν := nullSingletonClass_gaussianReal (v := 1) (by norm_num)
  exact prod_measure_zero_touching μ ν f hF midpointTent wall midpointTent_zero midpointTent_one midpointTent_pos hFEnd

end

end SixVertexJams.Brownian
