import AHPortCompat
import SixVertexJams.ProbeBridgeWeights

/-!
# Bounded test functions of a conditional prefix
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology BigOperators ENNReal

noncomputable section

/-- The conditional prefix, with its own time and variance scale. -/
def scaledScalarBridgePrefixLaw (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    {l m : ℕ} (hn : 0 < l + m) (d : ℕ) : ProbabilityMeasure UnitPath := by
  letI : IsProbabilityMeasure (scalarBridgeMeasure W hlam (l + m) d) := scalarBridgeMeasure_isProbability W hlam hn d
  let f (x : Fin (l + m) → ℕ) := scaledProbePath W lam (fun i : Fin l => x (Fin.castAdd m i))
  exact ⟨(scalarBridgeMeasure W hlam (l + m) d).map f,
    Measure.isProbabilityMeasure_map (measurable_of_countable f).aemeasurable⟩

theorem integral_scaledScalarBridgePrefixLaw (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    {l m : ℕ} (hn : 0 < l + m) (d : ℕ) {f : UnitPath → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂(scaledScalarBridgePrefixLaw W hlam hn d).toMeasure) =
      ∫ x : Fin l → ℕ, bridgePrefixWeight W lam l m d (∑ i, x i) * f (scaledProbePath W lam x)
        ∂probeProductMeasure W hlam l := by
  let g (x : Fin (l + m) → ℕ) (i : Fin l) := x (Fin.castAdd m i)
  let p := scaledProbePath W lam (n := l)
  have hp := measurable_scaledProbePath W lam l
  change (∫ x, f x ∂(scalarBridgeMeasure W hlam (l + m) d).map (p ∘ g)) = _
  rw [← Measure.map_map hp (measurable_of_countable g), scalarBridgeMeasure_map_prefix W hlam l m d hn,
    integral_map hp.aemeasurable hf.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x => f (p x))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (ENNReal.ofReal (bridgePrefixWeight W lam l m d (∑ i, x i))).toReal • f (p x) =
    bridgePrefixWeight W lam l m d (∑ i, x i) * f (p x)
  rw [ENNReal.toReal_ofReal (bridgePrefixWeight_nonneg W hlam _ _ _ _), smul_eq_mul]

private theorem standardizedEndpoint_eq_chordPrefix_end (W : Weights) (lam : ℝ) {l : ℕ} (x : Fin l → ℕ) :
    standardizedEndpoint W lam l (∑ i, x i) = chordPrefix (stepMean W lam) x l / probeBlockScale W lam l := by
  rw [← realPrefix_centered_eq_chordPrefix (stepMean W lam) x le_rfl, standardizedEndpoint,
    probeBlockScale, div_div, mul_comm (Real.sqrt (l : ℝ))]
  unfold realPrefix
  simp only [Fin.isLt, if_true, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, Nat.cast_sum]

theorem bridgePrefixPosition_eq_scaled_end (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    {l m : ℕ} (hl : 0 < l) (x : Fin l → ℕ) :
    bridgePrefixPosition W lam l m (∑ i, x i) =
      Real.sqrt ((l : ℝ) / ((l + m : ℕ) : ℝ)) * scaledProbePath W lam x unitTimeOne := by
  rw [scaledProbePath_unitTimeOne, bridgePrefixPosition, standardizedEndpoint, probeBlockScale,
    Real.sqrt_div (Nat.cast_nonneg l)]
  let ν := rowVariance ((W.c / W.b) ^ 2) lam
  have hS : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hl)
  have hN : 0 < Real.sqrt ((l + m : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < l + m))
  have hν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hlam)
  change ((↑(∑ i, x i : ℕ) : ℝ) - (l : ℝ) * stepMean W lam) / (Real.sqrt ν * Real.sqrt ((l + m : ℕ) : ℝ)) =
    Real.sqrt (l : ℝ) / Real.sqrt ((l + m : ℕ) : ℝ) *
      (((↑(∑ i, x i : ℕ) : ℝ) - (l : ℝ) * stepMean W lam) / Real.sqrt (l : ℝ) / Real.sqrt ν)
  field_simp [hS.ne', hN.ne', hν.ne']

theorem eventually_scaledProbePath_endpoint_tail (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (l : ℕ → ℕ) (hlam : ∀ j, 0 < lam j) (hLam : ∀ᶠ j in atTop, lam j ∈ K)
    (hl : Tendsto l atTop atTop) :
    ∃ c > 0, ∀ R > 0, ∀ᶠ j in atTop,
      (probeProductMeasure W (hlam j) (l j)).real {x | R < |scaledProbePath W (lam j) x unitTimeOne|} ≤
        2 * Real.exp (-c * R ^ 2) := by
  obtain ⟨v₀, hv₀, M, hM, hV⟩ := exists_variance_bounds W hK hPos
  obtain ⟨b, hb, hTail⟩ := exists_productMeasure_chordDeviation_tail W hK hPos
  refine ⟨b * v₀, mul_pos hb hv₀, ?_⟩
  intro R hR
  have hS := (tendsto_probeScale_atTop W hK hPos lam l hLam hl).const_mul_atTop hR
  filter_upwards [hLam, hl.eventually_gt_atTop 0, hS.eventually_ge_atTop (v₀ * R ^ 2)] with j hj hL hScale
  let ρ := probeBlockScale W (lam j) (l j)
  let v := stepMean W (lam j)
  let U := R * ρ
  let ν := rowVariance ((W.c / W.b) ^ 2) (lam j)
  have hν : 0 < ν := hv₀.trans_le (hV _ hj).1
  have hlR : 0 < (l j : ℝ) := by exact_mod_cast hL
  have hρ : 0 < ρ := mul_pos (Real.sqrt_pos.mpr hν) (Real.sqrt_pos.mpr hlR)
  have hU : 0 ≤ U := (mul_pos hR hρ).le
  have hM' : v₀ * R ^ 2 ≤ U ^ 2 / (l j : ℝ) := by
    change _ ≤ (R * (Real.sqrt ν * Real.sqrt (l j : ℝ))) ^ 2 / (l j : ℝ)
    rw [mul_pow, mul_pow, Real.sq_sqrt hν.le, Real.sq_sqrt hlR.le]
    rw [show R ^ 2 * (ν * (l j : ℝ)) / (l j : ℝ) = R ^ 2 * ν by field_simp]
    exact mul_le_mul_of_nonneg_right (hV _ hj).1 (sq_nonneg R) |>.trans_eq (mul_comm _ _)
  have hSubset : {x : Fin (l j) → ℕ | R < |scaledProbePath W (lam j) x unitTimeOne|} ⊆ chordDeviationEvent (l j) v U := by
    intro x hx
    change R < |scaledProbePath W (lam j) x unitTimeOne| at hx
    rw [scaledProbePath_unitTimeOne, standardizedEndpoint_eq_chordPrefix_end, abs_div, abs_of_pos hρ] at hx
    exact ⟨l j, le_rfl, (lt_div_iff₀ hρ).mp hx⟩
  have h := (measureReal_mono (μ := probeProductMeasure W (hlam j) (l j)) hSubset).trans (hTail _ hj hL U hU)
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hMin := le_min hM' (show v₀ * R ^ 2 ≤ U from hScale)
  linarith only [mul_le_mul_of_nonneg_left hMin hb.le]

end

end SixVertexJams.Probe
