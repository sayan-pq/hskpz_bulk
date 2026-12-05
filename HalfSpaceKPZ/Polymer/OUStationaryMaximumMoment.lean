module

public import HalfSpaceKPZ.Polymer.OUNoncollidingPairBound

/-! # Fourth integrability of the maximum in the stationary OU law -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem noncollidingOUStationaryLaw_eq_gaussian_withDensity (n : ℕ) :
    noncollidingOUStationaryLaw n =
      (ouStandardGaussianConfig n).withDensity
        (fun x ↦ ENNReal.ofReal ((ouVandermondeDet x)^2 / ouStationaryNormalizer n)) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi (fun _ ↦ volume)
  let ρ (x : Fin n → ℝ) := ∏ i, heatKernel 1 (x i)
  let w (x : Fin n → ℝ) := (ouVandermondeDet x)^2 / ouStationaryNormalizer n
  have hρ (x : Fin n → ℝ) : 0 ≤ ρ x := Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
  have mρ : Measurable ρ := Finset.measurable_prod _ fun i _ ↦
    (continuous_heatKernel 1).measurable.comp (measurable_pi_apply i)
  have mV : Measurable (ouVandermondeDet : (Fin n → ℝ) → ℝ) := by
    apply Continuous.measurable
    unfold ouVandermondeDet
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).pow _
  have mw : Measurable w := (mV.pow_const _).div_const _
  change noncollidingOUStationaryLaw n = (ouStandardGaussianConfig n).withDensity (fun x ↦ ENNReal.ofReal (w x))
  rw [ouStandardGaussianConfig_eq_withDensity,← withDensity_mul ν mρ.ennreal_ofReal mw.ennreal_ofReal]
  unfold noncollidingOUStationaryLaw
  congr 1
  funext x
  change ENNReal.ofReal (noncollidingOUStationaryWeight x / ouStationaryNormalizer n) =
    ENNReal.ofReal (ρ x)*ENNReal.ofReal (w x)
  rw [← ENNReal.ofReal_mul (hρ x)]
  congr 1
  unfold noncollidingOUStationaryWeight ρ w ouVandermondeDet
  ring

/-- A selected coordinate under the stationary finite OU law has finite
absolute moments, independent of any path regularity. -/
theorem memLp_ouCoordinateObservable_noncollidingOUStationaryLaw_pow {n : ℕ}
    (F : OUCoordinateObservable n) {q : ℕ} (hq : q ≠ 0) :
    MemLp F.observe (q:ℝ≥0∞) (noncollidingOUStationaryLaw (n+1)) := by
  let Z := ouStationaryNormalizer (n+1)
  let w (x : Fin (n+1) → ℝ) := (ouVandermondeDet x)^2 / Z
  have hZ : 0 < Z := ouStationaryNormalizer_pos _
  have hw (x : Fin (n+1) → ℝ) : 0 ≤ w x := div_nonneg (sq_nonneg _) hZ.le
  have mV : Measurable (ouVandermondeDet : (Fin (n+1) → ℝ) → ℝ) := by
    apply Continuous.measurable
    unfold ouVandermondeDet
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).pow _
  have mw : Measurable w := (mV.pow_const _).div_const _
  rw [noncollidingOUStationaryLaw_eq_gaussian_withDensity]
  apply (integrable_norm_rpow_iff F.measurable.aestronglyMeasurable
    (by exact_mod_cast hq) (by simp)).mp
  apply (integrable_withDensity_iff_integrable_smul' mw.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
  refine ((integrable_ouVandermondeDet_sq_mul_abs_observable_pow F hq).div_const Z).congr ?_
  exact Eventually.of_forall fun x ↦ by
    change (ouVandermondeDet x)^2 * |F.observe x|^q / Z =
      (ENNReal.ofReal (w x)).toReal • ‖F.observe x‖ ^ (q : ℝ≥0∞).toReal
    rw [ENNReal.toReal_ofReal (hw x),smul_eq_mul,Real.norm_eq_abs,ENNReal.toReal_natCast,Real.rpow_natCast]
    unfold w
    ring

theorem memLp_ouCoordinateObservable_noncollidingOUStationaryLaw {n : ℕ}
    (F : OUCoordinateObservable n) :
    MemLp F.observe 4 (noncollidingOUStationaryLaw (n+1)) := by
  simpa only [Nat.cast_ofNat] using
    memLp_ouCoordinateObservable_noncollidingOUStationaryLaw_pow F (by decide : (4:ℕ) ≠ 0)

end HalfSpaceKPZ.Polymer
