import AHPortCompat
import SixVertexJams.BrownianBridgeEndpoint
import SixVertexJams.GaussianPrefixLikelihood
import SixVertexJams.UnitPathMeasureExt

/-!
# Brownian bridge prefix likelihood

On the normalized prefix the bridge from zero to `b` is the Brownian
motion scaled by `sqrt t`, weighted by the Gaussian remaining-increment
density divided by the endpoint density. The identity is for full
continuous path measures.
-/

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

set_option backward.isDefEq.respectTransparency false

noncomputable section

def prefixTime (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : C(UnitTime, UnitTime) :=
  ⟨fun s => ⟨t * (s : ℝ), mul_nonneg ht₀ s.property.1,
    (mul_le_of_le_one_right ht₀ s.property.2).trans ht₁⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

/-- Restrict a unit path to `[0,t]` and rescale its time domain to `[0,1]`. -/
def brownianPrefixPath (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (f : UnitPath) : UnitPath :=
  f.comp (prefixTime t ht₀ ht₁)

theorem continuous_brownianPrefixPath (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Continuous (brownianPrefixPath t ht₀ ht₁) :=
  ContinuousMap.continuous_precomp _

private def prefixMotionTilt (t b : ℝ) : Measure UnitPath :=
  brownianUnitMeasure.withDensity (fun f =>
    ENNReal.ofReal (gaussianPrefixLikelihood t b (f unitTimeOne)))

/-- The weighted law of the scaled Brownian motion on the normalized
prefix. The likelihood already contains the normalizing denominator. -/
def weightedBrownianPrefixLaw (t b : ℝ) : Measure UnitPath :=
  (prefixMotionTilt t b).map (fun f : UnitPath => Real.sqrt t • f)

private theorem brownianUnitMeasure_endpoint_gaussian :
    brownianUnitMeasure.map (fun f => f unitTimeOne) = gaussianReal 0 1 := by
  have h := brownianUnitMeasure_linearCombination_gaussian
    (fun _ : Unit => unitTimeOne) (fun _ => 1)
  simpa [unitTimeOne] using h

private theorem continuous_endpointEval : Continuous (fun f : UnitPath => f unitTimeOne) :=
  continuous_eval_const (x := unitTimeOne)

private theorem prefixMotionTilt_isProbabilityMeasure {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (b : ℝ) : IsProbabilityMeasure (prefixMotionTilt t b) := by
  let F : UnitPath → ℝ := fun f => f unitTimeOne
  let w : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (gaussianPrefixLikelihood t b z)
  have hmF : Measurable F := continuous_endpointEval.measurable
  have hmw : Measurable w := (measurable_gaussianPrefixLikelihood _ _).ennreal_ofReal
  have he : (prefixMotionTilt t b).map F = gaussianReal (Real.sqrt t * b) (1 - t).toNNReal := by
    change (brownianUnitMeasure.withDensity (w ∘ F)).map F = _
    rw [map_withDensity_comp _ hmF hmw]
    change (brownianUnitMeasure.map (fun f => f unitTimeOne)).withDensity w = _
    rw [brownianUnitMeasure_endpoint_gaussian, weighted_gaussianPrefix_endpoint ht₀ ht₁]
  haveI : IsProbabilityMeasure ((prefixMotionTilt t b).map F) := by rw [he]; infer_instance
  exact Measure.isProbabilityMeasure_of_map hmF.aemeasurable

theorem weightedBrownianPrefixLaw_isProbabilityMeasure {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (b : ℝ) : IsProbabilityMeasure (weightedBrownianPrefixLaw t b) := by
  haveI := prefixMotionTilt_isProbabilityMeasure ht₀ ht₁ b
  exact Measure.isProbabilityMeasure_map
    ((continuous_id : Continuous (fun f : UnitPath => f)).const_smul (Real.sqrt t)).measurable.aemeasurable

/-- The likelihood representation with the density evaluated on the
already rescaled path. -/
theorem weightedBrownianPrefixLaw_eq_withDensity (t b : ℝ) :
    weightedBrownianPrefixLaw t b =
      (brownianUnitMeasure.map (fun f : UnitPath => Real.sqrt t • f)).withDensity
        (fun f => ENNReal.ofReal
          (gaussianPDFReal 0 (1 - t).toNNReal (b - f unitTimeOne) / gaussianPDFReal 0 1 b)) := by
  let F : UnitPath → UnitPath := fun f => Real.sqrt t • f
  let w : UnitPath → ℝ≥0∞ := fun f => ENNReal.ofReal
    (gaussianPDFReal 0 (1 - t).toNNReal (b - f unitTimeOne) / gaussianPDFReal 0 1 b)
  have hF : Measurable F := by unfold F; fun_prop
  have hw : Measurable w :=
    (((measurable_gaussianPDFReal _ _).comp
      (measurable_const.sub continuous_endpointEval.measurable)).div_const _).ennreal_ofReal
  change (brownianUnitMeasure.withDensity (w ∘ F)).map F = _
  exact map_withDensity_comp _ hF hw

private theorem timeScaled_bridge_variance {ι : Type*} [Fintype ι]
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (u : ι → UnitTime) (a : ι → ℝ) :
    bridgeTestVariance (fun i => prefixTime t ht₀ ht₁ (u i)) a =
      t * bridgeTestVariance u a + t * (1 - t) * (∑ i, a i * (u i : ℝ)) ^ 2 := by
  rw [bridge_variance_sub_time_square, bridge_variance_sub_time_square]
  let S : ℝ := ∑ i, a i * (u i : ℝ)
  let V : ℝ := ∑ i, ∑ j, (a i * a j) * min (u i : ℝ) (u j : ℝ)
  have hS : (∑ i, a i * (prefixTime t ht₀ ht₁ (u i) : ℝ)) = t * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a i * (t * (u i : ℝ)) = _
    ring
  have hV : (∑ i, ∑ j, (a i * a j) *
    min (prefixTime t ht₀ ht₁ (u i) : ℝ) (prefixTime t ht₀ ht₁ (u j) : ℝ)) = t * V := by
    dsimp only [V]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (a i * a j) * min (t * (u i : ℝ)) (t * (u j : ℝ)) =
      t * ((a i * a j) * min (u i : ℝ) (u j : ℝ))
    rcases le_total (u i : ℝ) (u j : ℝ) with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h ht₀)]
      ring
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h ht₀)]
      ring
  rw [hS, hV]
  change t * V - (t * S) ^ 2 = t * (V - S ^ 2) + t * (1 - t) * S ^ 2
  ring

private theorem weightedPrefix_linear_law {ι : Type*} [Fintype ι] {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (b : ℝ) (u : ι → UnitTime) (a : ι → ℝ) :
    (weightedBrownianPrefixLaw t b).map (fun f => ∑ i, a i * f (u i)) =
      gaussianReal (t * b * (∑ i, a i * (u i : ℝ)))
        (t * bridgeTestVariance u a + t * (1 - t) * (∑ i, a i * (u i : ℝ)) ^ 2).toNNReal := by
  let r := Real.sqrt t
  let S := ∑ i, a i * (u i : ℝ)
  let V := bridgeTestVariance u a
  let H : UnitPath → ℝ × ℝ := fun f => (linearBridgeTest u a f, f unitTimeOne)
  let w : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (gaussianPrefixLikelihood t b z)
  have hmH : Measurable H := (continuous_linearBridgeTest u a).measurable.prodMk continuous_endpointEval.measurable
  have hmw : Measurable w := (measurable_gaussianPrefixLikelihood _ _).ennreal_ofReal
  have hPair : (prefixMotionTilt t b).map H =
      (gaussianReal 0 V.toNNReal).prod (gaussianReal (r * b) (1 - t).toNNReal) := by
    change (brownianUnitMeasure.withDensity ((fun z : ℝ × ℝ => w z.2) ∘ H)).map H = _
    have hw₂ : Measurable (fun z : ℝ × ℝ => w z.2) := hmw.comp measurable_snd
    rw [map_withDensity_comp _ hmH hw₂]
    change (brownianUnitMeasure.map (fun f => (linearBridgeTest u a f, f unitTimeOne))).withDensity
      (fun z : ℝ × ℝ => w z.2) = _
    rw [brownianBridgeTest_endpoint_joint_law, ← prod_withDensity_right hmw,
      weighted_gaussianPrefix_endpoint ht₀ ht₁]
  let F : UnitPath → UnitPath := fun f => r • f
  let L : UnitPath → ℝ := fun f => ∑ i, a i * f (u i)
  let Q : ℝ × ℝ → ℝ := fun z => r * z.1 + r * S * z.2
  have hmF : Measurable F := by unfold F; fun_prop
  have hmL : Measurable L :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval_const (x := u i))).measurable
  have hmQ : Measurable Q := by unfold Q; fun_prop
  have hLin : L ∘ F = Q ∘ H := by
    funext f
    dsimp only [Function.comp_apply, L, F, Q, H, linearBridgeTest, ContinuousMap.smul_apply, smul_eq_mul]
    simp only [bridgeFromBrownian_apply, mul_sub, Finset.sum_sub_distrib]
    have hS : (∑ i, a i * ((u i : ℝ) * f unitTimeOne)) = S * f unitTimeOne := by
      dsimp only [S]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hA : (∑ i, a i * (r * f (u i))) = r * ∑ i, a i * f (u i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hS]
    change (∑ i, a i * (r * f (u i))) = _
    rw [hA]
    ring
  change ((prefixMotionTilt t b).map F).map L = _
  rw [Measure.map_map hmL hmF, hLin, ← Measure.map_map hmQ hmH, hPair]
  change (((gaussianReal 0 V.toNNReal).prod (gaussianReal (r * b) (1 - t).toNNReal)).map
    (fun z : ℝ × ℝ => r * z.1 + (r * S) * z.2)) = _
  rw [gaussianReal_prod_map_linear, mul_zero, zero_add]
  have hr : r ^ 2 = t := Real.sq_sqrt ht₀
  have hMean : r * S * (r * b) = t * b * S := by
    linear_combination (S * b) * hr
  change gaussianReal (r * S * (r * b)) _ = gaussianReal (t * b * S) _
  rw [hMean]
  congr 1
  apply NNReal.eq
  have hV : 0 ≤ V := bridgeTestVariance_nonneg _ _
  simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal V hV, Real.coe_toNNReal (1 - t) (sub_nonneg.mpr ht₁.le)]
  change r ^ 2 * V + (r * S) ^ 2 * (1 - t) = ((t * V + t * (1 - t) * S ^ 2).toNNReal : ℝ)
  have hnonneg : 0 ≤ t * V + t * (1 - t) * S ^ 2 :=
    add_nonneg (mul_nonneg ht₀ hV) (mul_nonneg (mul_nonneg ht₀ (sub_nonneg.mpr ht₁.le)) (sq_nonneg S))
  rw [Real.coe_toNNReal _ hnonneg, mul_pow, hr]
  ring

/-- Exact normalized-prefix law of the affine standard Brownian bridge. -/
theorem brownianUnitBridgeFromTo_prefix_law {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (b : ℝ) :
    (brownianUnitBridgeFromTo 0 b).map (brownianPrefixPath t ht₀ ht₁.le) =
      weightedBrownianPrefixLaw t b := by
  haveI := weightedBrownianPrefixLaw_isProbabilityMeasure ht₀ ht₁ b
  apply unitPathMeasure_ext_of_linear_evaluations
  intro ι _ u a
  have hM : Measurable (fun f : UnitPath => ∑ i, a i * f (u i)) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval_const (x := u i))).measurable
  rw [Measure.map_map hM (continuous_brownianPrefixPath t ht₀ ht₁.le).measurable]
  change (brownianUnitBridgeFromTo 0 b).map (fun f => ∑ i, a i * f (prefixTime t ht₀ ht₁.le (u i))) = _
  rw [brownianUnitBridgeFromTo_linearCombination_gaussian, weightedPrefix_linear_law ht₀ ht₁]
  have hMean : (∑ i, a i * unitChord 0 b (prefixTime t ht₀ ht₁.le (u i))) =
      t * b * ∑ i, a i * (u i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [unitChord_apply]
    change a i * (0 + (b - 0) * (t * (u i : ℝ))) = _
    ring
  rw [hMean]
  congr 2
  exact timeScaled_bridge_variance t ht₀ ht₁.le u a

end

end SixVertexJams.Brownian
