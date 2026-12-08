import AggarwalHuang.HermitianBridgeSharpSpectrumTail
import AggarwalHuang.HermitianQuadraticRayleighNet
import AggarwalHuang.HermitianSnapshot
import AggarwalHuang.WatermelonBoundaryComparison

/-!
# Point tails of the zero-endpoint Brownian watermelon

For the snapshot at a prescribed time, the Gaussian exponent retains
the Brownian bridge variance at that time. The complex Rayleigh net
gives an exponential factor in the number of lines.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal

noncomputable section

/-- The standard deviation of a unit bridge at the specified time. -/
abbrev bridgePointDeviation (t : UnitTime) : ℝ :=
  bridgeSnapshotScale t

theorem brownianUnitBridgeMeasure_eval_tail_at_deviation (t : UnitTime) {R : ℝ}
    (hR : 0 ≤ R) :
    brownianUnitBridgeMeasure {p | bridgePointDeviation t * R < |p t|} ≤
      ENNReal.ofReal (2 * Real.exp (-R^2/2)) := by
  let s := bridgePointDeviation t
  let E : Set ℝ := {x | s * R < |x|}
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hv : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) :=
    mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
  have hs2 : s^2 = (t : ℝ) * (1 - (t : ℝ)) := Real.sq_sqrt hv
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  have hScale : (gaussianReal 0 1).map (fun x : ℝ => s * x) =
      gaussianReal 0 ((t : ℝ) * (1 - (t : ℝ))).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    apply congrArg (gaussianReal 0)
    apply NNReal.eq
    change s ^ 2 = (((t : ℝ) * (1 - (t : ℝ))).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hv]
    exact hs2
  change brownianUnitBridgeMeasure ((fun p : UnitPath => p t) ⁻¹' E) ≤ _
  have hmul : Measurable (fun x : ℝ => s * x) := measurable_const.mul measurable_id
  rw [← Measure.map_apply (continuous_eval_const t).measurable hE,
    brownianUnitBridgeMeasure_eval_map, ← hScale,
    Measure.map_apply hmul hE]
  have hSub : (fun x : ℝ => s * x) ⁻¹' E ⊆ {x : ℝ | R < |x|} := by
    intro x hx
    change s * R < |s * x| at hx
    rw [abs_mul, abs_of_nonneg hs] at hx
    exact lt_of_mul_lt_mul_left hx hs
  have hTail := gaussianReal_standard_abs_tail R R hR
  rw [show R^2/2-R*R = -R^2/2 by ring] at hTail
  exact (measure_mono hSub).trans hTail

private theorem net_card_at_most_exp (n : ℕ) {a : ℝ} (ha : a ≤ 11 ^ (2 * n)) :
    a ≤ Real.exp (5 * (n : ℝ)) := by
  refine ha.trans ((pow_le_pow_left₀ (by norm_num) eleven_le_exp_five_halves _).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem hermitianBridgeEigenMeasure_snapshot_tail_quadratic (n : ℕ) (t : UnitTime) {R : ℝ}
    (hR : 0 ≤ R) :
    hermitianBridgeEigenMeasure n {p | bridgePointDeviation t * R < ‖p t‖} ≤
      ENNReal.ofReal (2 * Real.exp (5*(n : ℝ) - (529/1250)*R^2)) := by
  obtain ⟨F,hUnit,hCover,hCard⟩ := exists_complex_unit_net n
  let σ := bridgePointDeviation t
  let B : Set UnitPath := {p | σ * ((23/25 : ℝ)*R) < |p t|}
  let E (v : EuclideanSpace ℂ (Fin n)) : Set (HermitianBridgeDrivers n) :=
    hermitianRayleighPath v ⁻¹' B
  let A : Set (HermitianEigenPath n) := {p | σ * R < ‖p t‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (continuous_eval_const t).norm.measurable
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_eval_const t).abs.measurable
  have hSub : hermitianBridgeEigenPath ⁻¹' A ⊆ ⋃ v ∈ F, E v := by
    intro f hf
    change σ * R < ‖hermitianBridgeEigenPath f t‖ at hf
    have hs : 0 ≤ σ * R := mul_nonneg (Real.sqrt_nonneg _) hR
    have hIdx : ∃ i : Fin (Fintype.card (Fin n)),
        σ * R < ‖hermitianBridgeEigenPath f t i‖ := by
      by_contra! hAll
      exact hf.not_ge ((pi_norm_le_iff_of_nonneg hs).mpr hAll)
    obtain ⟨i, hi⟩ := hIdx
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    have hEig :
        ∃ i, σ * R < |(hermitianBridgeAt f t).property.eigenvalues i| :=
      ⟨e i, by simpa [Matrix.IsHermitian.eigenvalues, e, hermitianBridgeEigenPath,
        sortedEigenvalues, Real.norm_eq_abs] using hi⟩
    obtain ⟨v,hv,hLarge⟩ := exists_rayleigh_exceeds_of_eigenvalue_exceeds_quadratic
      (hermitianBridgeAt f t) (δ := 1/5) (by norm_num) hUnit hCover hEig
    refine mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,?_⟩⟩
    change σ * ((23/25 : ℝ)*R) < |hermitianRayleighPath v f t|
    rw [hermitianRayleighPath_apply]
    rw [show σ * ((23/25 : ℝ)*R) = (1-2*(1/5)^2)*(σ*R) by ring]
    exact hLarge
  have hEach (v) (hv : v ∈ F) :
      hermitianBridgeDriverMeasure n (E v) ≤
        ENNReal.ofReal (2 * Real.exp (- (529/1250)*R^2)) := by
    change hermitianBridgeDriverMeasure n (hermitianRayleighPath v ⁻¹' B) ≤ _
    rw [← Measure.map_apply (continuous_hermitianRayleighPath v).measurable hB,
      map_hermitianRayleighPath_of_norm_one v (hUnit v hv)]
    have hTail := brownianUnitBridgeMeasure_eval_tail_at_deviation t (mul_nonneg
      (by norm_num : 0 ≤ (23/25 : ℝ)) hR)
    rw [show -((23/25 : ℝ)*R)^2/2 = -(529/1250)*R^2 by ring] at hTail
    exact hTail
  change hermitianBridgeEigenMeasure n A ≤ _
  rw [hermitianBridgeEigenMeasure, Measure.map_apply continuous_hermitianBridgeEigenPath.measurable hA]
  refine (measure_mono hSub).trans ((measure_biUnion_finset_le F E).trans
    ((Finset.sum_le_sum hEach).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (5*(n : ℝ)) * (2 * Real.exp (-(529/1250)*R^2)) :=
      mul_le_mul_of_nonneg_right (net_card_at_most_exp n hCard) (by positivity)
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

/-- The bound obtained with the linear error estimate also follows from the quadratic one. -/
theorem hermitianBridgeEigenMeasure_snapshot_tail (n : ℕ) (t : UnitTime) {R : ℝ}
    (hR : 0 ≤ R) :
    hermitianBridgeEigenMeasure n {p | bridgePointDeviation t * R < ‖p t‖} ≤
      ENNReal.ofReal (2 * Real.exp (5*(n : ℝ) - (9/50)*R^2)) := by
  apply (hermitianBridgeEigenMeasure_snapshot_tail_quadratic n t hR).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  nlinarith only [sq_nonneg R]

/-- The fixed-time spectral norm is at most `(15/4)*√n` times the unit
bridge standard deviation outside an exponentially small event. -/
theorem hermitianBridgeEigenMeasure_snapshot_tail_fifteen_fourths (n : ℕ) (t : UnitTime) :
    hermitianBridgeEigenMeasure n
        {p | bridgeSnapshotScale t * ((15/4 : ℝ)*Real.sqrt n) < ‖p t‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(761/800 : ℝ)*(n : ℝ))) := by
  have h := hermitianBridgeEigenMeasure_snapshot_tail_quadratic n t
    (R := (15/4 : ℝ)*Real.sqrt n) (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    show 5*(n : ℝ) - (529/1250)*((15/4)^2*(n : ℝ)) = -(761/800 : ℝ)*n by ring] at h
  exact h

end

end AggarwalHuang
