import SixVertexJams.IndependentBridgeMesh
import SixVertexJams.BrownianBridgeWall
import SixVertexJams.WeylChamberIntegral
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The mesh likelihood converges to the Brownian nonintersection event
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable section

open SixVertexJams.Brownian

/-- Strict path order on the whole compact time interval. -/
def strictlyOrderedBridges (n : ℕ) : Set (BridgeFamily n) :=
  {p | ∀ t : UnitTime, StrictMono (fun i => p i t)}

private theorem isOpen_strictlyPositivePath :
    IsOpen {f : UnitPath | ∀ t : UnitTime, 0 < f t} := by
  apply Metric.isOpen_iff.mpr
  intro f hf
  obtain ⟨t₀, h₀, hmin⟩ := isCompact_univ.exists_isMinOn (⟨unitTimeZero, mem_univ _⟩) f.continuous.continuousOn
  refine ⟨f t₀, hf t₀, ?_⟩
  intro g hg t
  have hd := (ContinuousMap.dist_apply_le_dist (f := g) (g := f) t).trans_lt
    (Metric.mem_ball.mp hg)
  rw [Real.dist_eq] at hd
  change 0 < g t
  have hlow : f t₀ ≤ f t := hmin (mem_univ t)
  linarith only [(abs_lt.mp hd).1, hlow]

theorem isOpen_strictlyOrderedBridges (n : ℕ) : IsOpen (strictlyOrderedBridges n) := by
  have hE : strictlyOrderedBridges n = ⋂ (i : Fin n), ⋂ (j : Fin n), ⋂ (_ : i < j),
      (fun p : BridgeFamily n => p j - p i) ⁻¹' {f : UnitPath | ∀ t : UnitTime, 0 < f t} := by
    ext p
    simp only [strictlyOrderedBridges, StrictMono, mem_setOf_eq, mem_iInter, mem_preimage,
      ContinuousMap.sub_apply, sub_pos]
    exact ⟨fun h i j hij t => h t hij, fun h t i j hij => h i j hij t⟩
  rw [hE]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_strictlyPositivePath.preimage ((continuous_apply j).sub (continuous_apply i))

/-- Treat a tuple of scalar paths as one continuous vector-valued path. -/
def bridgeVectorPath {n : ℕ} (p : BridgeFamily n) : VectorUnitPath n :=
  ⟨fun t i => p i t, continuous_pi fun i => (p i).continuous⟩

@[simp] theorem bridgeVectorPath_apply {n : ℕ} (p : BridgeFamily n) (t : UnitTime) (i : Fin n) :
    bridgeVectorPath p t i = p i t := rfl

private theorem independentUnitBridges_map_pair {n : ℕ} (x y : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    (independentUnitBridges x y).map (fun p => (p i, p j)) =
      (brownianUnitBridgeFromTo (x i) (y i)).prod (brownianUnitBridgeFromTo (x j) (y j)) := by
  let μ (i : Fin n) := brownianUnitBridgeFromTo (x i) (y i)
  have hI : iIndepFun (fun i : Fin n => (Function.eval i : BridgeFamily n → UnitPath)) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).mp (hI.indepFun hij)
  change (Measure.pi μ).map (fun p => (p i, p j)) = (μ i).prod (μ j)
  rw [← (measurePreserving_eval μ i).map_eq, ← (measurePreserving_eval μ j).map_eq]
  exact h

private theorem affineUnitBridgeMeasure_one (x y : ℝ) :
    affineUnitBridgeMeasure 1 x y = brownianUnitBridgeFromTo x y := by
  unfold affineUnitBridgeMeasure brownianUnitBridgeFromTo
  congr 1
  funext p
  simp [add_comm]

private theorem independentUnitBridges_not_touch {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {i j : Fin n} (hij : i < j) :
    ∀ᵐ p ∂independentUnitBridges x y, p j - p i ∉ touchesAbove 0 := by
  let E : Set (UnitPath × UnitPath) := {p | p.1 - p.2 ∈ touchesAbove 0}
  have hE : MeasurableSet E := (continuous_fst.sub continuous_snd).measurable
    (measurableSet_touchesAbove 0)
  have hP : Measurable (fun p : BridgeFamily n => (p j, p i)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply i)
  rw [ae_iff]
  push_neg
  change independentUnitBridges x y ((fun p => (p j, p i)) ⁻¹' E) = 0
  rw [← Measure.map_apply hP hE, independentUnitBridges_map_pair x y (ne_of_gt hij),
    ← affineUnitBridgeMeasure_one, ← affineUnitBridgeMeasure_one]
  exact affineUnitBridgeMeasure_sub_touchesAbove zero_lt_one _ _ _ _ (hx hij) (hy hij)

/-- Almost surely a family either stays strictly ordered or crosses strictly. -/
theorem ae_strictlyOrderedBridges_or_crossing {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    ∀ᵐ p ∂independentUnitBridges x y, p ∈ strictlyOrderedBridges n ∨
      ∃ (i j : Fin n) (t : UnitTime), i < j ∧ p j t < p i t := by
  have hNT : ∀ᵐ p ∂independentUnitBridges x y, ∀ i j : Fin n, i < j → p j - p i ∉ touchesAbove 0 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i < j
    · filter_upwards [independentUnitBridges_not_touch hx hy h] with p hp
      exact fun _ => hp
    · exact ae_of_all _ fun _ hh => (h hh).elim
  filter_upwards [hNT] with p hp
  by_cases h : ∃ (i j : Fin n) (t : UnitTime), i < j ∧ p j t < p i t
  · exact Or.inr h
  · apply Or.inl
    intro t i j hij
    have hle (s : UnitTime) : p i s ≤ p j s := le_of_not_gt fun hh => h ⟨i, j, s, hij, hh⟩
    refine lt_of_le_of_ne (hle t) fun he => hp i j hij ?_
    exact ⟨fun s => by simpa only [ContinuousMap.zero_apply, ContinuousMap.sub_apply, sub_nonneg] using hle s,
      ⟨t, by simp [ContinuousMap.sub_apply, he]⟩⟩

private theorem measurable_meshOrdered {n : ℕ} (m : ℕ) :
    MeasurableSet {p : BridgeFamily n | ∀ j : Fin (m + 1), StrictMono (bridgeVectorPath p (heatMeshTime m j))} := by
  rw [show {p : BridgeFamily n | ∀ j : Fin (m + 1), StrictMono (bridgeVectorPath p (heatMeshTime m j))} =
      ⋂ j : Fin (m + 1), (fun p : BridgeFamily n => bridgeVectorPath p (heatMeshTime m j)) ⁻¹' strictChamber n by
    ext p; simp [strictChamber]]
  exact MeasurableSet.iInter fun j => (Measurable.of_eval fun i =>
    (continuous_eval_const (x := heatMeshTime m j)).measurable.comp (measurable_pi_apply i))
      (isOpen_strictChamber n).measurableSet

theorem measurable_heatMeshWeight_bridgeVectorPath {n : ℕ} (m : ℕ) :
    Measurable (fun p : BridgeFamily n => heatMeshWeight m (bridgeVectorPath p)) := by
  unfold heatMeshWeight
  apply Measurable.ite (measurable_meshOrdered m) _ measurable_const
  apply Finset.measurable_fun_prod
  intro j _
  unfold orderedHeatRatio
  have hCont (k : Fin (m + 1)) : Continuous (fun p : BridgeFamily n => bridgeVectorPath p (heatMeshTime m k)) :=
    continuous_pi fun i => (continuous_eval_const (x := heatMeshTime m k)).comp (continuous_apply i)
  have hD : Continuous (fun p : BridgeFamily n =>
      (Matrix.det (heatMatrix (1 / (m : ℝ)) (bridgeVectorPath p (heatMeshTime m j.castSucc))
        (bridgeVectorPath p (heatMeshTime m j.succ))))) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    dsimp only [heatMatrix, heatDensity]
    fun_prop
  apply hD.measurable.div
  apply Finset.measurable_fun_prod
  intro i _
  apply Continuous.measurable
  unfold heatDensity
  fun_prop

theorem ae_tendsto_heatMeshWeight {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    ∀ᵐ p ∂independentUnitBridges x y,
      Tendsto (fun m => ENNReal.ofReal (heatMeshWeight m (bridgeVectorPath p))) atTop
        (𝓝 ((strictlyOrderedBridges n).indicator (fun _ => 1) p)) := by
  filter_upwards [ae_strictlyOrderedBridges_or_crossing hx hy] with p hp
  rcases hp with h | ⟨i, j, t, hij, hCross⟩
  · rw [Set.indicator_of_mem h, ← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.tendsto 1).comp
      (tendsto_heatMeshWeight_one_of_strict (bridgeVectorPath p) h)
  · rw [Set.indicator_of_notMem (fun h => (h t hij).asymm hCross)]
    exact tendsto_const_nhds.congr' <|
      (eventually_heatMeshWeight_zero_of_crossing (bridgeVectorPath p) hij t hCross).mono
        (fun k hk => by
          change 0 = ENNReal.ofReal (heatMeshWeight k (bridgeVectorPath p))
          rw [hk, ENNReal.ofReal_zero])

/-- The expectations of the mesh weights converge to the exact probability of
strict nonintersection on the entire interval. -/
theorem tendsto_lintegral_heatMeshWeight {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    Tendsto (fun m => ∫⁻ p, ENNReal.ofReal (heatMeshWeight m (bridgeVectorPath p))
      ∂independentUnitBridges x y) atTop (𝓝 (independentUnitBridges x y (strictlyOrderedBridges n))) := by
  have hC := tendsto_lintegral_of_dominated_convergence (μ := independentUnitBridges x y)
    (F := fun m p => ENNReal.ofReal (heatMeshWeight m (bridgeVectorPath p)))
    (f := (strictlyOrderedBridges n).indicator fun _ => 1) (fun _ => 1)
    (fun m => (measurable_heatMeshWeight_bridgeVectorPath m).ennreal_ofReal)
    (fun m => ae_of_all _ fun p => by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
        (heatMeshWeight_mem_unit m (bridgeVectorPath p)).2)
    (by simp) (ae_tendsto_heatMeshWeight hx hy)
  simpa [lintegral_indicator (isOpen_strictlyOrderedBridges n).measurableSet] using hC

end

end SixVertexJams.Dyson
