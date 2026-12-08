import AHPortCompat
import SixVertexJams.BrownianBridgeMeshPositions

/-!
# Joint mesh law of independent Brownian bridges
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable section

open SixVertexJams.Brownian

abbrev BridgeFamily (n : ℕ) := Fin n → UnitPath

/-- Independent standard unit-variance bridges at prescribed endpoints. -/
def independentUnitBridges {n : ℕ} (x y : Fin n → ℝ) : Measure (BridgeFamily n) :=
  Measure.pi (fun i => brownianUnitBridgeFromTo (x i) (y i))

instance {n : ℕ} (x y : Fin n → ℝ) : IsProbabilityMeasure (independentUnitBridges x y) := by
  unfold independentUnitBridges
  infer_instance

theorem independentUnitBridges_endpoints_ae {n : ℕ} (x y : Fin n → ℝ) :
    ∀ᵐ p ∂independentUnitBridges x y, (fun i => p i unitTimeZero) = x ∧ (fun i => p i unitTimeOne) = y := by
  have h : ∀ᵐ p ∂independentUnitBridges x y, ∀ i, p i unitTimeZero = x i ∧ p i unitTimeOne = y i := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun j => brownianUnitBridgeFromTo (x j) (y j)) i).quasiMeasurePreserving.tendsto_ae.eventually
      (brownianUnitBridgeFromTo_endpoints_ae (x i) (y i))
  filter_upwards [h] with p hp
  exact ⟨funext fun i => (hp i).1, funext fun i => (hp i).2⟩

def independentBridgeMeshPositions {n : ℕ} (m : ℕ) (p : BridgeFamily n) : Fin m → Fin n → ℝ :=
  fun j i => bridgeMeshPositions m (p i) j

theorem measurable_independentBridgeMeshPositions {n : ℕ} (m : ℕ) :
    Measurable (@independentBridgeMeshPositions n m) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp ((continuous_bridgeMeshPositions m).measurable.comp (measurable_pi_apply i))

private def meshTranspose {n m : ℕ} (z : Fin n → Fin m → ℝ) : Fin m → Fin n → ℝ :=
  fun j i => z i j

private theorem measurable_meshTranspose (n m : ℕ) : Measurable (@meshTranspose n m) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

private theorem volume_meshTranspose (n m : ℕ) :
    (volume : Measure (Fin n → Fin m → ℝ)).map meshTranspose = (volume : Measure (Fin m → Fin n → ℝ)) := by
  change (volume : Measure (Fin n → Fin m → ℝ)).map meshTranspose =
    Measure.pi (fun _ => volume)
  symm
  let C : Fin n → Set (Set ℝ) := fun _ => {s | MeasurableSet s}
  let rectangles := Set.pi Set.univ '' Set.pi Set.univ C
  have hgen : MeasurableSpace.generateFrom rectangles = (inferInstance : MeasurableSpace (Fin n → ℝ)) :=
    generateFrom_eq_pi (fun _ => MeasurableSpace.generateFrom_measurableSet)
      (fun _ => isCountablySpanning_measurableSet)
  have hsys : IsPiSystem rectangles := IsPiSystem.pi fun _ => MeasurableSpace.isPiSystem_measurableSet
  have hspan : (volume : Measure (Fin n → ℝ)).FiniteSpanningSetsIn rectangles :=
    Measure.FiniteSpanningSetsIn.pi fun _ => (volume : Measure ℝ).toFiniteSpanningSetsIn
  apply Measure.pi_eq_generateFrom (C := fun _ => rectangles) (fun _ => hgen)
    (fun _ => hsys) (fun _ => hspan)
  intro s hs
  choose S hS hEq using hs
  have hs' (j : Fin m) : s j = Set.univ.pi (S j) := (hEq j).symm
  have hS' (j : Fin m) (i : Fin n) : MeasurableSet (S j i) := hS j i (by trivial)
  have he : meshTranspose ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => Set.univ.pi (fun j => S j i)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, hs', meshTranspose]
    exact forall_comm
  rw [Measure.map_apply (measurable_meshTranspose n m)
    (.univ_pi fun j => hs' j ▸ (.univ_pi (hS' j))), he]
  simp only [MeasureTheory.volume_pi, Measure.pi_pi, hs']
  exact Finset.prod_comm

/-- Independent bridges sampled at equal interior mesh times, arranged by time. -/
def independentBridgeMeshDensity {n m : ℕ} (x y : Fin n → ℝ) (z : Fin m → Fin n → ℝ) : ℝ :=
  ∏ i, bridgeMeshPositionDensity (x i) (y i) (fun j => z j i)

theorem measurable_independentBridgeMeshDensity {n m : ℕ} (x y : Fin n → ℝ) :
    Measurable (@independentBridgeMeshDensity n m x y) := by
  apply Finset.measurable_fun_prod
  intro i _
  exact (measurable_bridgeMeshPositionDensity (x i) (y i)).comp
    (Measurable.of_eval fun j => (measurable_pi_apply i).comp (measurable_pi_apply j))

private theorem integrable_bridgeMeshPositionDensity {m : ℕ} (hm : 0 < m) (x y : ℝ) :
    Integrable (@bridgeMeshPositionDensity m x y) := by
  refine ⟨(measurable_bridgeMeshPositionDensity x y).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (bridgeMeshPositionDensity_nonneg x y))]
  rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
    ← brownianUnitBridgeMeshPositions_law hm]
  haveI : IsProbabilityMeasure ((brownianUnitBridgeFromTo x y).map (bridgeMeshPositions m)) :=
    Measure.isProbabilityMeasure_map (continuous_bridgeMeshPositions m).measurable.aemeasurable
  simp

theorem independentBridgeMeshPositions_law {n m : ℕ} (hm : 0 < m) (x y : Fin n → ℝ) :
    (independentUnitBridges x y).map (independentBridgeMeshPositions m) =
      volume.withDensity (fun z => ENNReal.ofReal (independentBridgeMeshDensity x y z)) := by
  let E (p : BridgeFamily n) (i : Fin n) := bridgeMeshPositions m (p i)
  have hE : Measurable E := Measurable.of_eval fun i =>
    (continuous_bridgeMeshPositions m).measurable.comp (measurable_pi_apply i)
  let μ (i : Fin n) := brownianUnitBridgeFromTo (x i) (y i)
  letI (i : Fin n) : IsProbabilityMeasure ((μ i).map (bridgeMeshPositions m)) :=
    Measure.isProbabilityMeasure_map (continuous_bridgeMeshPositions m).measurable.aemeasurable
  change ((Measure.pi μ).map (meshTranspose ∘ E)) = _
  rw [← Measure.map_map (measurable_meshTranspose n m) hE]
  change ((Measure.pi μ).map (fun p i => bridgeMeshPositions m (p i))).map meshTranspose = _
  rw [Measure.pi_map_pi (f := fun _ => bridgeMeshPositions m) (fun _ =>
    (continuous_bridgeMeshPositions m).measurable.aemeasurable)]
  simp_rw [show ∀ i, (μ i).map (bridgeMeshPositions m) =
      volume.withDensity (fun d => ENNReal.ofReal (bridgeMeshPositionDensity (x i) (y i) d))
    from fun _ => brownianUnitBridgeMeshPositions_law hm _ _]
  rw [pi_withDensity_ofReal (fun _ => volume) (fun i => bridgeMeshPositionDensity (x i) (y i))
    (fun _ => integrable_bridgeMeshPositionDensity hm _ _) (fun _ => bridgeMeshPositionDensity_nonneg _ _),
    ← MeasureTheory.volume_pi]
  change (volume.withDensity ((fun z => ENNReal.ofReal (independentBridgeMeshDensity x y z)) ∘
    meshTranspose)).map meshTranspose = _
  rw [map_withDensity_comp _ (measurable_meshTranspose n m)
    (measurable_independentBridgeMeshDensity x y).ennreal_ofReal, volume_meshTranspose]

end

end SixVertexJams.Dyson
