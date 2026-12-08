import AggarwalHuang.BridgePointTail
import AggarwalHuang.HermitianGaussianRow
import SixVertexJams.HermitianSpectralBridgeTransition

/-!
# The fixed-time spectrum of a Hermitian Brownian bridge
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal NNReal

noncomputable section

def bridgeSnapshotScale (t : UnitTime) : ℝ :=
  Real.sqrt ((t:ℝ)*(1-(t:ℝ)))

theorem bridgeSnapshotScale_nonneg (t : UnitTime) : 0 ≤ bridgeSnapshotScale t :=
  Real.sqrt_nonneg _

theorem bridgeSnapshotScale_pos {t : UnitTime} (ht₀ : 0 < (t:ℝ)) (ht₁ : (t:ℝ) < 1) :
    0 < bridgeSnapshotScale t := Real.sqrt_pos.mpr (mul_pos ht₀ (sub_pos.mpr ht₁))

theorem sortedEigenvalues_hermitianOfCoordinates_smul {n : ℕ}
    {a : ℝ} (ha : 0 ≤ a) (z : HermitianCoordinate n → ℝ) :
    sortedEigenvalues (hermitianOfCoordinates (a • z)) =
      a • sortedEigenvalues (hermitianOfCoordinates z) := by
  funext i
  let j := finCongr (Fintype.card_fin n) i.rev
  have h := congrFun (finiteIncreasingEigenvalues_hermitianOfCoordinates_smul ha z) j
  simpa only [j, Pi.smul_apply, finiteIncreasingEigenvalues, increasingEigenvalues,
    Equiv.symm_apply_apply, Fin.rev_rev] using h

theorem hermitianBridgeCoordinateAt_map (n : ℕ) (t : UnitTime) :
    (hermitianBridgeDriverMeasure n).map (fun f => hermitianBridgeCoordinateAt f t) =
      (standardGaussianCoordinates (HermitianCoordinate n)).map (fun z => bridgeSnapshotScale t • z) := by
  let F (p : HermitianCoordinate n → UnitPath) := fun i => p i t
  have hF : Measurable F := (continuous_pi fun i => (continuous_eval_const t).comp
    (continuous_apply i)).measurable
  have hE : (fun f : HermitianBridgeDrivers n => hermitianBridgeCoordinateAt f t) =
      F ∘ hermitianBridgeCoordinatePaths := rfl
  have hMap : (gaussianReal 0 1).map (fun r : ℝ => bridgeSnapshotScale t*r) =
      gaussianReal 0 ((t:ℝ)*(1-(t:ℝ))).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    apply congrArg (gaussianReal 0)
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))]
    exact Real.sq_sqrt (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))
  rw [hE, ← Measure.map_map hF continuous_hermitianBridgeCoordinatePaths.measurable,
    hermitianBridgeCoordinatePaths_law, standardGaussianCoordinates]
  change (Measure.pi (fun _ : HermitianCoordinate n => brownianUnitBridgeMeasure)).map
      (fun p i => p i t) =
    (Measure.pi (fun _ : HermitianCoordinate n => gaussianReal 0 1)).map
      (fun p i => bridgeSnapshotScale t * p i)
  have hS : ∀ _ : HermitianCoordinate n,
      AEMeasurable (fun r : ℝ => bridgeSnapshotScale t*r) (gaussianReal 0 1) :=
    fun _ => (measurable_const.mul measurable_id).aemeasurable
  rw [Measure.pi_map_pi (fun i => (continuous_eval_const t).measurable.aemeasurable),
    Measure.pi_map_pi hS]
  simp only [brownianUnitBridgeMeasure_eval_map, hMap]

/-- A snapshot is the decreasing standard Gaussian Hermitian
spectrum multiplied by the scalar bridge standard deviation. -/
theorem hermitianBridgeEigenMeasure_map_eval (n : ℕ) (t : UnitTime) :
    (hermitianBridgeEigenMeasure n).map (fun p => p t) =
      (standardGaussianCoordinates (HermitianCoordinate n)).map
        (fun z => bridgeSnapshotScale t • sortedEigenvalues (hermitianOfCoordinates z)) := by
  let H := fun z : HermitianCoordinate n → ℝ => sortedEigenvalues (hermitianOfCoordinates z)
  have hH : Continuous H := continuous_sortedEigenvalues.comp continuous_hermitianOfCoordinates
  have he : (fun p : HermitianEigenPath n => p t) ∘ hermitianBridgeEigenPath =
      H ∘ (fun f => hermitianBridgeCoordinateAt f t) := by
    funext f
    exact congrArg sortedEigenvalues (hermitianBridgeAt_eq_hermitianOfCoordinates f t)
  rw [hermitianBridgeEigenMeasure,
    Measure.map_map (continuous_eval_const t).measurable continuous_hermitianBridgeEigenPath.measurable,
    he, ← Measure.map_map hH.measurable (continuous_hermitianBridgeCoordinateAt t).measurable,
    hermitianBridgeCoordinateAt_map]
  have hS : Measurable (fun z : HermitianCoordinate n → ℝ => bridgeSnapshotScale t • z) :=
    (show Continuous (fun z : HermitianCoordinate n → ℝ => bridgeSnapshotScale t • z) from
      continuous_id.const_smul (bridgeSnapshotScale t)).measurable
  rw [Measure.map_map hH.measurable hS]
  congr 1
  funext z
  exact sortedEigenvalues_hermitianOfCoordinates_smul (bridgeSnapshotScale_nonneg t) z

end

end AggarwalHuang
