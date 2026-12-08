import AHPortCompat
import SixVertexJams.BrownianLaw

/-!
# The standard Brownian bridge

Subtracting the linear endpoint interpolation from the continuous
Brownian motion gives the centered Gaussian bridge. Its covariance is
`min(s,t) - s t`.
-/

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section

def unitTimeOne : UnitTime := ⟨1, ⟨zero_le_one, le_rfl⟩⟩

def unitTimePath : UnitPath := ⟨Subtype.val, continuous_subtype_val⟩

/-- Subtract a path's linear endpoint displacement. -/
def bridgeFromBrownian (f : UnitPath) : UnitPath :=
  f - f unitTimeOne • unitTimePath

theorem continuous_bridgeFromBrownian : Continuous bridgeFromBrownian := by
  let g : UnitPath → UnitPath := fun f => f unitTimeOne • unitTimePath
  have hg : Continuous g := by
    change Continuous ((fun f : UnitPath => f unitTimeOne) • (fun _ : UnitPath => unitTimePath))
    exact (continuous_eval_const unitTimeOne : Continuous (fun f : UnitPath => f unitTimeOne)).smul
      (continuous_const (y := unitTimePath))
  change Continuous ((id : UnitPath → UnitPath) - g)
  exact continuous_id.sub hg

theorem bridgeFromBrownian_apply (f : UnitPath) (t : UnitTime) :
    bridgeFromBrownian f t = f t - (t : ℝ) * f unitTimeOne := by
  change f t - f unitTimeOne * (t : ℝ) = _
  ring

/-- The law of the continuous standard bridge on the unit interval. -/
def brownianUnitBridgeMeasure : Measure UnitPath :=
  brownianUnitMeasure.map bridgeFromBrownian

instance : IsProbabilityMeasure brownianUnitBridgeMeasure :=
  Measure.isProbabilityMeasure_map continuous_bridgeFromBrownian.measurable.aemeasurable

theorem brownianUnitMeasure_zero_ae :
    ∀ᵐ f ∂brownianUnitMeasure, f unitTimeZero = 0 := by
  change ∀ᵐ f ∂normalProduct.map brownianUnitSample, f unitTimeZero = 0
  exact (ae_map_iff aemeasurable_brownianUnitSample
    ((isClosed_eq (continuous_eval_const (x := unitTimeZero)) continuous_const).measurableSet)).2
      (Eventually.of_forall brownianUnitSample_zero)

theorem brownianUnitBridgeMeasure_endpoints_ae :
    ∀ᵐ f ∂brownianUnitBridgeMeasure, f unitTimeZero = 0 ∧ f unitTimeOne = 0 := by
  change ∀ᵐ f ∂brownianUnitMeasure.map bridgeFromBrownian, f unitTimeZero = 0 ∧ f unitTimeOne = 0
  apply (ae_map_iff continuous_bridgeFromBrownian.measurable.aemeasurable ?_).2
  · filter_upwards [brownianUnitMeasure_zero_ae] with f hf
    rw [bridgeFromBrownian_apply, bridgeFromBrownian_apply, hf]
    simp [unitTimeZero, unitTimeOne]
  · exact ((isClosed_eq (continuous_eval_const (x := unitTimeZero)) continuous_const).inter
      (isClosed_eq (continuous_eval_const (x := unitTimeOne)) continuous_const)).measurableSet

def bridgeEvalTimes {ι : Type*} (t : ι → UnitTime) : Option ι → UnitTime :=
  fun i => i.elim unitTimeOne t

def bridgeEvalCoefficients {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) : Option ι → ℝ :=
  fun i => i.elim (-(∑ j, a j * (t j : ℝ))) a

private theorem bridge_combination_eq_extended {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) (f : UnitPath) :
    (∑ i, a i * bridgeFromBrownian f (t i)) =
      ∑ i : Option ι, bridgeEvalCoefficients t a i * f (bridgeEvalTimes t i) := by
  simp only [Fintype.sum_option, bridgeEvalCoefficients, bridgeEvalTimes, Option.elim_none,
    Option.elim_some, bridgeFromBrownian_apply]
  have h : (∑ j, a j * ((t j : ℝ) * f unitTimeOne)) =
      (∑ j, a j * (t j : ℝ)) * f unitTimeOne := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [mul_sub, Finset.sum_sub_distrib, h]
  ring

theorem bridge_covariance_eq_extended {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) :
    (∑ i : Option ι, ∑ j : Option ι,
        (bridgeEvalCoefficients t a i * bridgeEvalCoefficients t a j) *
          min (bridgeEvalTimes t i : ℝ) (bridgeEvalTimes t j : ℝ)) =
      ∑ i, ∑ j, (a i * a j) * (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ)) := by
  let S : ℝ := ∑ j, a j * (t j : ℝ)
  let K := fun i j => (a i * a j) * min (t i : ℝ) (t j : ℝ)
  simp only [Fintype.sum_option, bridgeEvalCoefficients, bridgeEvalTimes, Option.elim_none,
    Option.elim_some, unitTimeOne, min_self, mul_one, min_eq_right (t _).property.2,
    min_eq_left (t _).property.2]
  change (-S) * (-S) + (∑ j, (-S * a j) * (t j : ℝ)) +
      (∑ i, ((a i * -S) * (t i : ℝ) + ∑ j, K i j)) =
    ∑ i, ∑ j, (a i * a j) * (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ))
  have h₁ : (∑ j, (-S * a j) * (t j : ℝ)) = -S * S := by
    conv_rhs => rw [show S = ∑ j, a j * (t j : ℝ) from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h₂ : (∑ i, (a i * -S) * (t i : ℝ)) = -S * S := by
    rw [← h₁]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h₃ : (∑ i, ∑ j, (a i * a j) * ((t i : ℝ) * (t j : ℝ))) = S ^ 2 := by
    dsimp only [S]
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Finset.sum_add_distrib, h₁, h₂]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  change _ = (∑ i, ∑ j, K i j) - (∑ i, ∑ j, (a i * a j) * ((t i : ℝ) * (t j : ℝ)))
  rw [h₃]
  ring

/-- Every finite linear combination of standard bridge evaluations is
centered Gaussian, with the standard bridge covariance. -/
theorem brownianUnitBridgeMeasure_linearCombination_gaussian {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) :
    brownianUnitBridgeMeasure.map (fun p => ∑ i, a i * p (t i)) =
      gaussianReal 0 (∑ i, ∑ j, (a i * a j) *
        (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ))).toNNReal := by
  let H : UnitPath → ℝ := fun p => ∑ i, a i * p (t i)
  have hC : Continuous H :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval_const (x := t i))
  have hEq : H ∘ bridgeFromBrownian = fun p =>
      ∑ i : Option ι, bridgeEvalCoefficients t a i * p (bridgeEvalTimes t i) :=
    funext (bridge_combination_eq_extended t a)
  change brownianUnitBridgeMeasure.map H = _
  rw [brownianUnitBridgeMeasure, Measure.map_map hC.measurable continuous_bridgeFromBrownian.measurable,
    hEq, brownianUnitMeasure_linearCombination_gaussian, bridge_covariance_eq_extended]


/-- The affine chord with the two specified endpoint values. -/
def unitChord (x y : ℝ) : UnitPath :=
  ContinuousMap.const UnitTime x + (y - x) • unitTimePath

theorem unitChord_apply (x y : ℝ) (t : UnitTime) :
    unitChord x y t = x + (y - x) * (t : ℝ) := rfl

/-- The Brownian bridge with prescribed endpoints on the unit interval. -/
def brownianUnitBridgeFromTo (x y : ℝ) : Measure UnitPath :=
  brownianUnitBridgeMeasure.map (fun f => f + unitChord x y)

instance (x y : ℝ) : IsProbabilityMeasure (brownianUnitBridgeFromTo x y) :=
  Measure.isProbabilityMeasure_map (continuous_id.add continuous_const).measurable.aemeasurable

theorem brownianUnitBridgeFromTo_endpoints_ae (x y : ℝ) :
    ∀ᵐ f ∂brownianUnitBridgeFromTo x y, f unitTimeZero = x ∧ f unitTimeOne = y := by
  change ∀ᵐ f ∂brownianUnitBridgeMeasure.map (fun f => f + unitChord x y),
    f unitTimeZero = x ∧ f unitTimeOne = y
  apply (ae_map_iff (continuous_id.add continuous_const).measurable.aemeasurable ?_).2
  · filter_upwards [brownianUnitBridgeMeasure_endpoints_ae] with f hf
    change f unitTimeZero + unitChord x y unitTimeZero = x ∧
      f unitTimeOne + unitChord x y unitTimeOne = y
    rw [hf.1, hf.2, zero_add, zero_add, unitChord_apply, unitChord_apply]
    constructor
    · simp [unitTimeZero]
    · simp [unitTimeOne]
  · exact ((isClosed_eq (continuous_eval_const (x := unitTimeZero)) continuous_const).inter
      (isClosed_eq (continuous_eval_const (x := unitTimeOne)) continuous_const)).measurableSet

/-- The bridge with a general affine mean has the same centered covariance. -/
theorem brownianUnitBridgeFromTo_linearCombination_gaussian {ι : Type*} [Fintype ι]
    (x y : ℝ) (t : ι → UnitTime) (a : ι → ℝ) :
    (brownianUnitBridgeFromTo x y).map (fun p => ∑ i, a i * p (t i)) =
      gaussianReal (∑ i, a i * unitChord x y (t i))
        (∑ i, ∑ j, (a i * a j) *
          (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ))).toNNReal := by
  let H : UnitPath → ℝ := fun p => ∑ i, a i * p (t i)
  let m := ∑ i, a i * unitChord x y (t i)
  have hH : Measurable H :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval_const (x := t i))).measurable
  have hM : Measurable (fun p : UnitPath => p + unitChord x y) :=
    (continuous_id.add continuous_const).measurable
  have hm : Measurable (fun z : ℝ => z + m) := measurable_id.add_const _
  have hEq : (H ∘ fun p : UnitPath => p + unitChord x y) =
      (fun z : ℝ => z + m) ∘ H := by
    funext p
    simp only [Function.comp_apply, H, m, ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib]
  change (brownianUnitBridgeFromTo x y).map H = gaussianReal m _
  rw [brownianUnitBridgeFromTo, Measure.map_map hH hM, hEq, ← Measure.map_map hm hH]
  change (brownianUnitBridgeMeasure.map (fun p => ∑ i, a i * p (t i))).map (fun z => z + m) = _
  rw [brownianUnitBridgeMeasure_linearCombination_gaussian, gaussianReal_map_add_const, zero_add]

end

end SixVertexJams.Brownian
