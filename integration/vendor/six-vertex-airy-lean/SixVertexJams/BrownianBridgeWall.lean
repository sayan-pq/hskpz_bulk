import AHPortCompat
import SixVertexJams.BrownianMidpoint
import SixVertexJams.UnitPathMeasureExt

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- Affine unit-interval bridge with fixed endpoints and centered noise scaled by (c). -/
def affineUnitBridgeMeasure (c x y : ℝ) : Measure UnitPath :=
  brownianUnitBridgeMeasure.map (fun f => unitChord x y + c • f)

instance (c x y : ℝ) : IsProbabilityMeasure (affineUnitBridgeMeasure c x y) :=
  Measure.isProbabilityMeasure_map
    (continuous_const.add (continuous_id.const_smul c)).measurable.aemeasurable

private theorem unitChord_smul (c x y : ℝ) : c • unitChord x y = unitChord (c * x) (c * y) := by
  ext t
  simp only [ContinuousMap.smul_apply, smul_eq_mul, unitChord_apply]
  ring

@[simp] theorem unitChord_zero (x y : ℝ) : unitChord x y unitTimeZero = x := by
  simp [unitChord_apply, unitTimeZero]

@[simp] theorem unitChord_one (x y : ℝ) : unitChord x y unitTimeOne = y := by
  simp [unitChord_apply, unitTimeOne]

theorem affineUnitBridgeMeasure_endpoints_ae (c x y : ℝ) :
    ∀ᵐ f ∂affineUnitBridgeMeasure c x y, f unitTimeZero = x ∧ f unitTimeOne = y := by
  apply (ae_map_iff (continuous_const.add (continuous_id.const_smul c)).measurable.aemeasurable ?_).2
  · filter_upwards [brownianUnitBridgeMeasure_endpoints_ae] with f hf
    simp [ContinuousMap.add_apply, ContinuousMap.smul_apply, hf.1, hf.2]
  · exact ((isClosed_eq (continuous_eval_const (x := unitTimeZero)) continuous_const).inter
      (isClosed_eq (continuous_eval_const (x := unitTimeOne)) continuous_const)).measurableSet

theorem brownianUnitBridgeMeasure_map_neg :
    brownianUnitBridgeMeasure.map (fun f : UnitPath => -f) = brownianUnitBridgeMeasure := by
  apply unitPathMeasure_ext_of_linear_evaluations
  intro ι _ t a
  let h : UnitPath → ℝ := fun f => ∑ i, a i * f (t i)
  have hC : Continuous h :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_eval_const (x := t i)))
  have hN : Continuous (fun f : UnitPath => -f) := continuous_neg
  change (brownianUnitBridgeMeasure.map (fun f : UnitPath => -f)).map h = brownianUnitBridgeMeasure.map h
  rw [Measure.map_map hC.measurable hN.measurable,
    show h ∘ (fun f : UnitPath => -f) = (fun z : ℝ => -z) ∘ h from by
      funext f
      simp [h, Finset.sum_neg_distrib],
    ← Measure.map_map (continuous_neg : Continuous (fun z : ℝ => -z)).measurable hC.measurable]
  simp only [h, brownianUnitBridgeMeasure_linearCombination_gaussian, gaussianReal_map_neg, neg_zero]

theorem affineUnitBridgeMeasure_map_neg (c x y : ℝ) :
    (affineUnitBridgeMeasure c x y).map (fun f : UnitPath => -f) =
      affineUnitBridgeMeasure c (-x) (-y) := by
  let T (x y : ℝ) : UnitPath → UnitPath := fun f => unitChord x y + c • f
  have hT (x y : ℝ) : Measurable (T x y) :=
    (continuous_const.add (continuous_id.const_smul c)).measurable
  have hN : Measurable (fun f : UnitPath => -f) := continuous_neg.measurable
  change (brownianUnitBridgeMeasure.map (T x y)).map (fun f : UnitPath => -f) =
    brownianUnitBridgeMeasure.map (T (-x) (-y))
  rw [Measure.map_map hN (hT x y)]
  conv_rhs => rw [← brownianUnitBridgeMeasure_map_neg, Measure.map_map (hT (-x) (-y)) hN]
  apply congrArg (fun g : UnitPath → UnitPath => brownianUnitBridgeMeasure.map g)
  funext f
  apply ContinuousMap.ext
  intro t
  simp only [Function.comp_apply, T, ContinuousMap.neg_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, unitChord_apply]
  ring

theorem affineUnitBridgeMeasure_eq_scaled {c : ℝ} (hc : c ≠ 0) (x y : ℝ) :
    affineUnitBridgeMeasure c x y = (brownianUnitBridgeFromTo (x / c) (y / c)).map (fun f => c • f) := by
  have hC : Measurable (fun f : UnitPath => c • f) := (continuous_id.const_smul c).measurable
  have hT : Measurable (fun f : UnitPath => f + unitChord (x / c) (y / c)) :=
    (continuous_id.add continuous_const).measurable
  rw [brownianUnitBridgeFromTo, Measure.map_map hC hT, affineUnitBridgeMeasure]
  apply congrArg (fun g : UnitPath → UnitPath => brownianUnitBridgeMeasure.map g)
  funext f
  simp [smul_add, unitChord_smul, mul_div_cancel₀ _ hc, add_comm]

theorem affineUnitBridgeMeasure_touchesAbove {c : ℝ} (hc : 0 < c) (x y : ℝ) (wall : UnitPath)
    (hx : wall unitTimeZero < x) (hy : wall unitTimeOne < y) :
    affineUnitBridgeMeasure c x y (touchesAbove wall) = 0 := by
  have hScale : Measurable (fun f : UnitPath => c • f) := (continuous_id.const_smul c).measurable
  rw [affineUnitBridgeMeasure_eq_scaled hc.ne', Measure.map_apply hScale (measurableSet_touchesAbove wall)]
  have hEq : (fun f : UnitPath => c • f) ⁻¹' touchesAbove wall = touchesAbove (c⁻¹ • wall) := by
    ext f
    simp only [mem_preimage, touchesAbove, mem_setOf_eq, ContinuousMap.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨hA, t, hE⟩
      refine ⟨fun u => ?_, t, ?_⟩
      · have ht := mul_le_mul_of_nonneg_left (hA u) (inv_nonneg.mpr hc.le)
        simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using ht
      · have ht := congrArg (fun z : ℝ => c⁻¹ * z) hE
        simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using ht
    · rintro ⟨hA, t, hE⟩
      refine ⟨fun u => ?_, t, ?_⟩
      · have ht := mul_le_mul_of_nonneg_left (hA u) hc.le
        simpa [← mul_assoc, mul_inv_cancel₀ hc.ne'] using ht
      · have ht := congrArg (c * ·) hE
        simpa [← mul_assoc, mul_inv_cancel₀ hc.ne'] using ht
  rw [hEq]
  apply brownianUnitBridgeFromTo_measure_touchesAbove
  · simpa only [ContinuousMap.smul_apply, smul_eq_mul, div_eq_inv_mul] using
      mul_lt_mul_of_pos_left hx (inv_pos.mpr hc)
  · simpa only [ContinuousMap.smul_apply, smul_eq_mul, div_eq_inv_mul] using
      mul_lt_mul_of_pos_left hy (inv_pos.mpr hc)

theorem measurableSet_touchesBelow (wall : UnitPath) :
    MeasurableSet {f : UnitPath | wall - f ∈ touchesAbove 0} :=
  (continuous_const.sub continuous_id).measurable (measurableSet_touchesAbove 0)

theorem affineUnitBridgeMeasure_touchesBelow {c : ℝ} (hc : 0 < c) (x y : ℝ) (wall : UnitPath)
    (hx : x < wall unitTimeZero) (hy : y < wall unitTimeOne) :
    affineUnitBridgeMeasure c x y {f : UnitPath | wall - f ∈ touchesAbove 0} = 0 := by
  have hNeg : Measurable (fun f : UnitPath => -f) := continuous_neg.measurable
  have hE : {f : UnitPath | wall - f ∈ touchesAbove 0} =
      (fun f : UnitPath => -f) ⁻¹' touchesAbove (-wall) := by
    ext f
    simp only [mem_setOf_eq, mem_preimage, touchesAbove, ContinuousMap.sub_apply,
      ContinuousMap.neg_apply, ContinuousMap.zero_apply, sub_nonneg, neg_le_neg_iff, sub_eq_zero,
      neg_inj]
    exact and_congr_right fun _ => exists_congr fun _ => eq_comm
  rw [hE, ← Measure.map_apply hNeg (measurableSet_touchesAbove (-wall)), affineUnitBridgeMeasure_map_neg]
  exact affineUnitBridgeMeasure_touchesAbove hc (-x) (-y) (-wall)
    (neg_lt_neg hx) (neg_lt_neg hy)

theorem affineUnitBridgeMeasure_sub_touchesAbove {c : ℝ} (hc : 0 < c) (x y u v : ℝ)
    (hx : u < x) (hy : v < y) :
    ((affineUnitBridgeMeasure c x y).prod (affineUnitBridgeMeasure c u v))
      {p | p.1 - p.2 ∈ touchesAbove 0} = 0 := by
  let E : Set (UnitPath × UnitPath) := {p | p.1 - p.2 ∈ touchesAbove 0}
  have hE : MeasurableSet E :=
    (continuous_fst.sub continuous_snd).measurable (measurableSet_touchesAbove 0)
  have hSect (f : UnitPath) : (fun g : UnitPath => (g, f)) ⁻¹' E = touchesAbove f := by
    ext g
    simp [E, touchesAbove, ContinuousMap.sub_apply, sub_nonneg, sub_eq_zero]
  change ((affineUnitBridgeMeasure c x y).prod (affineUnitBridgeMeasure c u v)) E = 0
  rw [Measure.prod_apply_symm hE]
  have h0 : (fun f => affineUnitBridgeMeasure c x y ((fun g => (g, f)) ⁻¹' E)) =ᵐ[affineUnitBridgeMeasure c u v]
      (fun _ => 0) := by
    filter_upwards [affineUnitBridgeMeasure_endpoints_ae c u v] with f hf
    rw [hSect]
    exact affineUnitBridgeMeasure_touchesAbove hc x y f (hf.1 ▸ hx) (hf.2 ▸ hy)
  rw [lintegral_congr_ae h0, lintegral_zero]

end

end SixVertexJams.Brownian
