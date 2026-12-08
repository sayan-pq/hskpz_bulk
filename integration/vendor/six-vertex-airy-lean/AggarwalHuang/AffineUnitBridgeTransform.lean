import SixVertexJams.BrownianBridgeWall

/-!
# Affine height transforms of scalar Brownian bridges
-/

namespace AggarwalHuang

open MeasureTheory SixVertexJams.Brownian

noncomputable section

theorem affineUnitBridgeMeasure_map_affine (c x y s v : ℝ) :
    (affineUnitBridgeMeasure c x y).map (fun p : UnitPath => s • p+ContinuousMap.const _ v) =
      affineUnitBridgeMeasure (s*c) (s*x+v) (s*y+v) := by
  have h1 : Measurable (fun p : UnitPath => s • p+ContinuousMap.const _ v) :=
    ((continuous_id.const_smul s).add continuous_const).measurable
  have h2 : Measurable (fun p : UnitPath => unitChord x y+c • p) :=
    (continuous_const.add (continuous_id.const_smul c)).measurable
  unfold affineUnitBridgeMeasure
  rw [Measure.map_map h1 h2]
  congr 1
  funext p
  ext t
  simp only [Function.comp_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.const_apply,unitChord_apply]
  ring

end

end AggarwalHuang
