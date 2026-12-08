import AggarwalHuang.MediumScaleEstimate
import AggarwalHuang.HermitianSnapshot
import AggarwalHuang.HermitianTopEigenvalueTail

/-!
# The medium-scale estimate for Brownian Gibbs ensembles
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The top eigenvalue lower tail at the time in (6.22). -/
theorem hasHermitianTopSnapshotBound : HasHermitianTopSnapshotBound := by
  refine ⟨5 * Real.exp 1, by positivity, 1/20000, by norm_num, fun m => ?_⟩
  let τ := highPointUnitTime
  let σ := bridgeSnapshotScale τ
  let x := (5/4 : ℝ)*σ*Real.sqrt ((m+1 : ℕ):ℝ)
  let E : Set (Fin (Fintype.card (Fin (m+1))) → ℝ) := {w | w 0 ≤ x}
  have hE : MeasurableSet E := measurableSet_le (measurable_pi_apply 0) measurable_const
  have hσ : 0 < σ := bridgeSnapshotScale_pos
    (by norm_num [τ,highPointUnitTime,highPointFraction])
    (by norm_num [τ,highPointUnitTime,highPointFraction])
  change hermitianBridgeEigenMeasure (m+1) ((fun p => p τ) ⁻¹' E) ≤ _
  rw [← Measure.map_apply (continuous_eval_const τ).measurable hE,
    hermitianBridgeEigenMeasure_map_eval]
  let H := fun z : HermitianCoordinate (m+1) → ℝ => σ • sortedEigenvalues (hermitianOfCoordinates z)
  have hH : Measurable H :=
    ((continuous_sortedEigenvalues.comp continuous_hermitianOfCoordinates).const_smul σ).measurable
  change (standardGaussianCoordinates (HermitianCoordinate (m+1))).map H E ≤ _
  rw [Measure.map_apply hH hE]
  refine (measure_mono (show H ⁻¹' E ⊆
    {z | finiteIncreasingEigenvalues (hermitianOfCoordinates z) (Fin.last m) <
      (4/3 : ℝ)*Real.sqrt ((m:ℝ)+1)} from ?_)).trans ?_
  · intro z hz
    have he : (finCongr (Fintype.card_fin (m+1))).symm (Fin.last m) =
        (0 : Fin (Fintype.card (Fin (m+1)))).rev := by
      apply Fin.ext
      simp [Fin.val_rev]
    change σ * sortedEigenvalues (hermitianOfCoordinates z) 0 ≤ x at hz
    rw [show x = σ*((5/4)*Real.sqrt ((m+1 : ℕ):ℝ)) by dsimp only [x]; ring] at hz
    have h := le_of_mul_le_mul_left hz hσ
    change finiteIncreasingEigenvalues (hermitianOfCoordinates z) (Fin.last m) < _
    rw [finiteIncreasingEigenvalues, he, increasingEigenvalues, Fin.rev_rev]
    simp only [Nat.cast_add, Nat.cast_one] at h
    have hRatio : (5 / 4 : ℝ) < 4 / 3 := by norm_num
    exact h.trans_lt (mul_lt_mul_of_pos_right hRatio (Real.sqrt_pos.mpr (by positivity)))
  · conv_rhs =>
      rw [show -(1/20000 : ℝ)*((m+1 : ℕ):ℝ) = -((m:ℝ)+1)/20000 by push_cast; ring]
    exact hermitianTopEigenvalue_standard_lower_tail_explicit m le_rfl

/-- Lemma 6.6 with its logarithmic probability bound. -/
theorem exists_highPointInterval_logCubeTail :
    ∃ C > 1, ∀ (μ : Measure Ensemble) [IsProbabilityMeasure μ],
      HasBrownianGibbs 1 μ → ∀ (m : ℕ) (T : ℝ),
        μ (highPointIntervalEvent m T) ≤
          ENNReal.ofReal (C*Real.exp (-(Real.log ((m+1 : ℕ) : ℝ))^3)) :=
  exists_highPointInterval_logCubeTail_of_snapshot hasHermitianTopSnapshotBound

/-- Proposition 6.3 for every probability law with diffusion-one Brownian Gibbs. -/
theorem hasMediumScaleEstimates_of_gibbs {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) : HasMediumScaleEstimates μ :=
  hasMediumScaleEstimates_of_snapshot hasHermitianTopSnapshotBound hG

end

end AggarwalHuang
