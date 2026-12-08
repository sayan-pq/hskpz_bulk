import AggarwalHuang.BridgeHeightTailComparison

/-!
# Simultaneous lower bounds under ordered bridge boundaries

Finite increasing cylinder tests compare closed pointwise lower bounds.
A dense set of times recovers the event that a path stays above a
continuous profile on its entire interval.
-/

namespace AggarwalHuang

open TopologicalSpace Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal BigOperators

noncomputable section

private def aboveAtSites {k n : ℕ} (sites : Fin k → Fin n × UnitTime) (x : Fin k → ℝ) :
    Set (BridgeFamily n) :=
  {p | ∀ j, x j ≤ bridgeSites sites p j}

private theorem measurableSet_aboveAtSites {k n : ℕ}
    (sites : Fin k → Fin n × UnitTime) (x : Fin k → ℝ) :
    MeasurableSet (aboveAtSites sites x) := by
  have hEq : aboveAtSites sites x = ⋂ j : Fin k, {p | x j ≤ bridgeSites sites p j} := by
    ext p
    simp [aboveAtSites]
  rw [hEq]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const
    ((continuous_apply j).comp (continuous_bridgeSites sites)).measurable

/-- Moving endpoints and walls upward increases the probability of any
finite system of lower constraints at chosen bridge sites. -/
theorem unitBridgeAvoidance_finite_above_compare {k n : ℕ}
    {a a' b b' : Fin n → ℝ} (ha : a ≤ a') (hb : b ≤ b')
    {l l' u u' : UnitTime → EReal}
    (hl : Continuous l) (hl' : Continuous l') (hu : Continuous u) (hu' : Continuous u')
    (hlo : l ≤ l') (hup : u ≤ u') (sites : Fin k → Fin n × UnitTime) (x : Fin k → ℝ)
    (hE : 0 < independentUnitBridges a b (unitBridgeAvoidanceEvent l u))
    (hE' : 0 < independentUnitBridges a' b' (unitBridgeAvoidanceEvent l' u')) :
    let H := aboveAtSites sites x
    let μ := independentUnitBridges a b
    let ν := independentUnitBridges a' b'
    μ (H ∩ unitBridgeAvoidanceEvent l u) / μ (unitBridgeAvoidanceEvent l u) ≤
      ν (H ∩ unitBridgeAvoidanceEvent l' u') / ν (unitBridgeAvoidanceEvent l' u') := by
  classical
  intro H μ ν
  let E := unitBridgeAvoidanceEvent (n := n) l u
  let E' := unitBridgeAvoidanceEvent (n := n) l' u'
  let F (j : ℕ) (z : Fin k → ℝ) := ∏ i, closedRamp j (z i - x i)
  have hF (j : ℕ) : Continuous (F j) := by
    apply continuous_finsetProd
    intro i _
    exact continuous_const.min <| continuous_const.max <| continuous_const.add <|
      continuous_const.mul <| (continuous_apply i).sub continuous_const
  have hFm (j : ℕ) : Monotone (F j) := by
    unfold F
    intro z w h
    apply Finset.prod_le_prod₀ (fun _ _ => clipUnit_nonneg _)
    intro i _
    exact clipUnit_mono (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (h i) _) (Nat.cast_nonneg j)) _)
  have hFI (j : ℕ) (z : Fin k → ℝ) : F j z ∈ Icc 0 1 := by
    refine ⟨Finset.prod_nonneg (fun _ _ => clipUnit_nonneg _), ?_⟩
    simpa only [F, Finset.prod_const_one] using!
      (Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => clipUnit_nonneg
        (1 + (j:ℝ)*(z i-x i))) (fun i _ => clipUnit_le_one _))
  have hn (j : ℕ) := unitBridgeAvoidance_expectation_compare ha hb hl hl' hu hu'
    hlo hup sites (F j) (hF j) (hFm j) (hFI j)
  have hMeasH : MeasurableSet H := measurableSet_aboveAtSites sites x
  have hPoint (p : BridgeFamily n) :
      Tendsto (fun j => F j (bridgeSites sites p)) atTop (𝓝 (H.indicator 1 p)) := by
    have hProd := tendsto_finsetProd (Finset.univ : Finset (Fin k)) (fun i _ =>
      tendsto_closedRamp (bridgeSites sites p i - x i))
    have hLimit : (∏ i, if 0 ≤ bridgeSites sites p i - x i then (1 : ℝ) else 0) =
        H.indicator 1 p := by
      by_cases hp : p ∈ H
      · rw [Set.indicator_of_mem hp, Pi.one_apply]
        simp only [sub_nonneg]
        exact Finset.prod_eq_one fun i _ => if_pos (hp i)
      · rw [Set.indicator_of_notMem hp]
        have hFail : ¬ ∀ i, x i ≤ bridgeSites sites p i := hp
        push_neg at hFail
        obtain ⟨i,hi⟩ := hFail
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (by linarith only [hi]))
    rwa [hLimit] at hProd
  have hLim (ρ : Measure (BridgeFamily n)) [IsFiniteMeasure ρ] (W : Set (BridgeFamily n)) :
      Tendsto (fun j => ∫ p in W, F j (bridgeSites sites p) ∂ρ)
        atTop (𝓝 ((ρ.restrict W).real H)) := by
    rw [← integral_indicator_one hMeasH]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => ((hF j).comp (continuous_bridgeSites sites)).measurable.aestronglyMeasurable)
      (integrable_const _) ?_ (ae_of_all _ hPoint)
    intro j
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFI _ _).1]
      exact (hFI _ _).2
  simp only [integral_const, smul_eq_mul, mul_one] at hn
  have h := le_of_tendsto_of_tendsto ((hLim μ E).mul tendsto_const_nhds)
    (tendsto_const_nhds.mul (hLim ν E')) (Eventually.of_forall hn)
  rw [measureReal_restrict_apply hMeasH, measureReal_restrict_apply hMeasH] at h
  have hμ : μ (H ∩ E) / μ E ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top _ _) hE.ne'
  have hν : ν (H ∩ E') / ν E' ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top _ _) hE'.ne'
  apply (ENNReal.toReal_le_toReal hμ hν).mp
  rw [ENNReal.toReal_div, ENNReal.toReal_div]
  apply (div_le_div_iff₀
    (ENNReal.toReal_pos hE.ne' (measure_ne_top _ _))
    (ENNReal.toReal_pos hE'.ne' (measure_ne_top _ _))).mpr
  convert h using 1
  · simp only [measureReal_def, Measure.restrict_apply_univ]
  · simp only [measureReal_def, Measure.restrict_apply_univ, mul_comm]

/-- Moving endpoints and walls upward increases the probability that a
fixed rank stays above a continuous threshold throughout the interval. -/
theorem unitBridgeAvoidance_abovePath_compare {n : ℕ}
    {a a' b b' : Fin n → ℝ} (ha : a ≤ a') (hb : b ≤ b')
    {l l' u u' : UnitTime → EReal}
    (hl : Continuous l) (hl' : Continuous l') (hu : Continuous u) (hu' : Continuous u')
    (hlo : l ≤ l') (hup : u ≤ u') (i : Fin n)
    (g : UnitPath)
    (hE : 0 < independentUnitBridges a b (unitBridgeAvoidanceEvent l u))
    (hE' : 0 < independentUnitBridges a' b' (unitBridgeAvoidanceEvent l' u')) :
    let H : Set (BridgeFamily n) := {p | ∀ t, g t ≤ p i t}
    let μ := independentUnitBridges a b
    let ν := independentUnitBridges a' b'
    μ (H ∩ unitBridgeAvoidanceEvent l u) / μ (unitBridgeAvoidanceEvent l u) ≤
      ν (H ∩ unitBridgeAvoidanceEvent l' u') / ν (unitBridgeAvoidanceEvent l' u') := by
  intro H μ ν
  let E := unitBridgeAvoidanceEvent (n := n) l u
  let E' := unitBridgeAvoidanceEvent (n := n) l' u'
  let t := denseSeq UnitTime
  let sites (k : ℕ) (j : Fin k) := (i, t j.val)
  let x (k : ℕ) (j : Fin k) := g (t j.val)
  let Hk (k : ℕ) := aboveAtSites (sites k) (x k)
  have hHk (k : ℕ) : MeasurableSet (Hk k) := measurableSet_aboveAtSites _ _
  have hAnti : Antitone Hk := by
    intro k j hkj p hp v
    exact hp (Fin.castLE hkj v)
  have hEq (W : Set (BridgeFamily n)) : (⋂ k, Hk k ∩ W) = H ∩ W := by
    ext p
    constructor
    · intro hp
      have hEach := mem_iInter.mp hp
      have hc : IsClosed {s : UnitTime | g s ≤ p i s} :=
        isClosed_le g.continuous (p i).continuous
      have hRange : range t ⊆ {s : UnitTime | g s ≤ p i s} := by
        rintro s ⟨k,rfl⟩
        exact (hEach (k+1)).1 ⟨k,Nat.lt_succ_self _⟩
      have hDense : DenseRange t := denseRange_denseSeq _
      have hSub := closure_minimal hRange hc
      rw [hDense.closure_range] at hSub
      exact ⟨fun s => hSub (mem_univ s), (hEach 0).2⟩
    · intro hp
      exact mem_iInter.mpr fun k => ⟨fun j => hp.1 (t j.val), hp.2⟩
  have hLim (ρ : Measure (BridgeFamily n)) [IsFiniteMeasure ρ]
      (W : Set (BridgeFamily n)) (hW : MeasurableSet W) :
      Tendsto (fun k => ρ (Hk k ∩ W) / ρ W) atTop (𝓝 (ρ (H ∩ W) / ρ W)) := by
    have hT := tendsto_measure_iInter_atTop (μ := ρ)
      (s := fun k => Hk k ∩ W) (fun k => ((hHk k).inter hW).nullMeasurableSet)
      (fun k j h => inter_subset_inter_left _ (hAnti h)) ⟨0, measure_ne_top _ _⟩
    rw [hEq W] at hT
    by_cases h0 : ρ W = 0
    · have hNull (k : ℕ) : ρ (Hk k ∩ W) = 0 := measure_mono_null inter_subset_right h0
      have hNull' : ρ (H ∩ W) = 0 := measure_mono_null inter_subset_right h0
      simp only [hNull,hNull',tendsto_const_nhds]
    · simp only [div_eq_mul_inv]
      exact ENNReal.Tendsto.mul_const hT (Or.inr (ENNReal.inv_ne_top.mpr h0))
  exact le_of_tendsto_of_tendsto (hLim μ E (measurableSet_unitBridgeAvoidanceEvent hl hu))
    (hLim ν E' (measurableSet_unitBridgeAvoidanceEvent hl' hu'))
    (Eventually.of_forall fun k => unitBridgeAvoidance_finite_above_compare ha hb
      hl hl' hu hu' hlo hup (sites k) (x k) hE hE')

end

end AggarwalHuang
