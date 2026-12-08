import SixVertexJams.TwoSidedBrownianMoments
import SixVertexJams.UnitPathMeasureExt
import SixVertexJams.BrownianBridgeEndpoint
import SixVertexJams.AnchoredProbePath

/-!
# Two-sided Brownian windows from independent unit paths
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

instance (a b : ℝ) : MeasurableSpace C(Icc a b, ℝ) := borel _
instance (a b : ℝ) : BorelSpace C(Icc a b, ℝ) := ⟨rfl⟩

private theorem min_clippedScaled {x y S : ℝ} (hS : 0 < S) (hx : x ≤ S) (hy : y ≤ S) :
    S * min (Probe.clippedTime (x / S) : ℝ) (Probe.clippedTime (y / S) : ℝ) =
      max 0 (min x y) := by
  change S * min (clipUnit (x / S)) (clipUnit (y / S)) = _
  have hCL (z : ℝ) (hz : z ≤ S) : clipUnit (z / S) = max 0 z / S := by
    unfold clipUnit
    rw [min_eq_right (max_le zero_le_one ((div_le_one hS).2 hz))]
    simpa only [zero_div] using max_div_div_right hS.le 0 z
  rw [hCL x hx, hCL y hy, min_div_div_right hS.le]
  have hMax : min (max 0 x) (max 0 y) = max 0 (min x y) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (max_le_max le_rfl h)]
    · rw [min_eq_right h, min_eq_right (max_le_max le_rfl h)]
  rw [hMax]
  field_simp

/-- On a window inside `[-S,S]`, two-sided Brownian motion is obtained
by gluing two independent scaled unit Brownian paths with a reversed
sign on the negative side. -/
theorem twoSidedBrownianMeasure_window_eq_unitProduct {T S : ℝ}
    (hTS : T ≤ S) (hS : 0 < S) :
    twoSidedBrownianMeasure.map (windowRestriction T) =
      (brownianUnitMeasure.prod brownianUnitMeasure).map
        (fun p => windowRestriction T (Real.sqrt S • Probe.glueUnitProbePath S p)) := by
  let Y := Icc (-T) T
  letI : CompactSpace Y := isCompact_iff_compactSpace.1 isCompact_Icc
  let F : Probe.ContinuousPath → C(Y, ℝ) := windowRestriction T
  let G : UnitPath × UnitPath → C(Y, ℝ) :=
    fun p => windowRestriction T (Real.sqrt S • Probe.glueUnitProbePath S p)
  have hF : Continuous F := ContinuousMap.continuous_precomp _
  have hG : Continuous G :=
    hF.comp ((Probe.continuous_glueUnitProbePath S).const_smul _)
  change twoSidedBrownianMeasure.map F = (brownianUnitMeasure.prod brownianUnitMeasure).map G
  apply continuousPathMeasure_ext_of_linear_evaluations
  intro ι _ u a
  let E : C(Y, ℝ) → ℝ := fun f => ∑ i, a i * f (u i)
  have hE : Measurable E := (continuous_finset_sum _ fun i _ =>
    continuous_const.mul (continuous_eval_const (x := u i))).measurable
  change (twoSidedBrownianMeasure.map F).map E =
    ((brownianUnitMeasure.prod brownianUnitMeasure).map G).map E
  rw [Measure.map_map hE hF.measurable, Measure.map_map hE hG.measurable]
  change twoSidedBrownianMeasure.map (fun f => ∑ i, a i * f (u i : ℝ)) = _
  rw [twoSidedBrownianMeasure_linearCombination_gaussian]
  let uNeg (i : ι) := Probe.clippedTime (-(u i : ℝ) / S)
  let uPos (i : ι) := Probe.clippedTime ((u i : ℝ) / S)
  let A : UnitPath → ℝ := fun f => ∑ i, a i * f (uNeg i)
  let B : UnitPath → ℝ := fun f => ∑ i, a i * f (uPos i)
  let H : ℝ × ℝ → ℝ := fun x => (-Real.sqrt S) * x.1 + Real.sqrt S * x.2
  have hA : Measurable A := (continuous_finset_sum _ fun i _ =>
    continuous_const.mul (continuous_eval_const (x := uNeg i))).measurable
  have hB : Measurable B := (continuous_finset_sum _ fun i _ =>
    continuous_const.mul (continuous_eval_const (x := uPos i))).measurable
  have hH : Measurable H :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hEq : E ∘ G = H ∘ Prod.map A B := by
    funext p
    change (∑ i, a i * (Real.sqrt S * (p.2 (uPos i) - p.1 (uNeg i)))) =
      (-Real.sqrt S) * (∑ i, a i * p.1 (uNeg i)) +
        Real.sqrt S * (∑ i, a i * p.2 (uPos i))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hEq, ← Measure.map_map hH (hA.prodMap hB), ← Measure.map_prod_map _ _ hA hB]
  change _ = ((brownianUnitMeasure.map (fun f => ∑ i, a i * f (uNeg i))).prod
    (brownianUnitMeasure.map (fun f => ∑ i, a i * f (uPos i)))).map H
  rw [brownianUnitMeasure_linearCombination_gaussian, brownianUnitMeasure_linearCombination_gaussian]
  unfold H
  rw [gaussianReal_prod_map_linear, mul_zero, mul_zero, add_zero, neg_sq, Real.sq_sqrt hS.le]
  congr 1
  apply NNReal.eq
  have hVar (i j : ι) :
      twoSidedCovariance (u i) (u j) =
        S * min (uNeg i : ℝ) (uNeg j : ℝ) + S * min (uPos i : ℝ) (uPos j : ℝ) := by
    have hpos (k : ι) : (u k : ℝ) ≤ S := (u k).property.2.trans hTS
    have hneg (k : ι) : -(u k : ℝ) ≤ S := (neg_le.mp (u k).property.1).trans hTS
    rw [twoSidedCovariance, min_clippedScaled hS (hneg i) (hneg j),
      min_clippedScaled hS (hpos i) (hpos j), add_comm]
  have hSum :
      (∑ i, ∑ j, (a i * a j) * twoSidedCovariance (u i) (u j)) =
        S * (∑ i, ∑ j, (a i * a j) * min (uNeg i : ℝ) (uNeg j : ℝ)) +
        S * (∑ i, ∑ j, (a i * a j) * min (uPos i : ℝ) (uPos j : ℝ)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, hVar]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hSum]
  have hNeg := brownianCovariance_nonneg uNeg a
  have hPos := brownianCovariance_nonneg uPos a
  rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg hS.le hNeg) (mul_nonneg hS.le hPos)),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ hS.le,
    Real.coe_toNNReal _ hNeg, Real.coe_toNNReal _ hPos]

end

end SixVertexJams.Brownian
