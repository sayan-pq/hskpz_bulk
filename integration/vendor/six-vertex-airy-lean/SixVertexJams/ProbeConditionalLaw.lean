import AHPortCompat
import SixVertexJams.ProbeDonsker
import SixVertexJams.BrownianBridge

/-!
# Conditional probe walk measures and their finite prefix densities
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology BigOperators ENNReal

noncomputable section

/-- The subset of the product space with prescribed endpoint displacement. -/
def endpointFiber (n d : ℕ) : Set (Fin n → ℕ) := {x | (∑ i, x i) = d}

/-- The conditional distribution corresponding to the scalar bridge. -/
def scalarBridgeMeasure (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n d : ℕ) : Measure (Fin n → ℕ) :=
  let μ := probeProductMeasure W hlam n
  (μ (endpointFiber n d))⁻¹ • μ.restrict (endpointFiber n d)

theorem scalarBridgeMeasure_isProbability (W : Weights) {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hn : 0 < n) (d : ℕ) : IsProbabilityMeasure (scalarBridgeMeasure W hlam n d) := by
  let μ := probeProductMeasure W hlam n
  have hP := endpointMass_pos W hlam hn d
  have hM : μ.real (endpointFiber n d) = endpointMass W lam n d := probeProductMeasure_sum_eq_endpointMass W hlam n d
  have h0 : μ (endpointFiber n d) ≠ 0 := by
    intro h
    rw [Measure.real, h, ENNReal.toReal_zero] at hM
    exact hP.ne' hM.symm
  constructor
  rw [scalarBridgeMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)

theorem scalarBridgeMeasure_real_apply (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n d : ℕ)
    (A : Set (Fin n → ℕ)) :
    (scalarBridgeMeasure W hlam n d).real A = scalarBridgeProbability W lam n d A := by
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  rw [scalarBridgeMeasure, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, Measure.restrict_apply hA]
  change ((probeProductMeasure W hlam n).real (endpointFiber n d))⁻¹ *
    (probeProductMeasure W hlam n).real (A ∩ endpointFiber n d) = _
  rw [show (probeProductMeasure W hlam n).real (endpointFiber n d) = endpointMass W lam n d from
      probeProductMeasure_sum_eq_endpointMass W hlam n d,
    show (probeProductMeasure W hlam n).real (A ∩ endpointFiber n d) = endpointEventMass W lam n d A from
      probeProductMeasure_endpointEventMass W hlam n d A,
    scalarBridgeProbability, div_eq_mul_inv, mul_comm]

/-- The exact normalized scalar bridge path law, with centered start zero. -/
def scaledScalarBridgeLaw (W : Weights) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ProbabilityMeasure UnitPath := by
  letI : IsProbabilityMeasure (scalarBridgeMeasure W hlam n d) := scalarBridgeMeasure_isProbability W hlam hn d
  exact ⟨(scalarBridgeMeasure W hlam n d).map (scaledProbePath W lam),
    Measure.isProbabilityMeasure_map (measurable_scaledProbePath W lam n).aemeasurable⟩

/-- The bridge likelihood of a prefix with total displacement (e). -/
def bridgePrefixWeight (W : Weights) (lam : ℝ) (l m d e : ℕ) : ℝ :=
  if e ≤ d then endpointMass W lam m (d - e) / endpointMass W lam (l + m) d else 0

theorem bridgePrefixWeight_nonneg (W : Weights) {lam : ℝ} (hlam : 0 < lam) (l m d e : ℕ) :
    0 ≤ bridgePrefixWeight W lam l m d e := by
  unfold bridgePrefixWeight
  split_ifs
  · exact div_nonneg (endpointMass_nonneg W hlam _ _) (endpointMass_nonneg W hlam _ _)
  · exact le_rfl

private theorem lintegral_bridgePrefixWeight (W : Weights) {lam : ℝ} (hlam : 0 < lam) (l m d : ℕ)
    (A : Set (Fin l → ℕ)) :
    (∫⁻ x in A, ENNReal.ofReal (bridgePrefixWeight W lam l m d (∑ i, x i)) ∂probeProductMeasure W hlam l) =
      ENNReal.ofReal (∑ e : Fin (d + 1), endpointEventMass W lam l e.val A *
        (endpointMass W lam m (d - e.val) / endpointMass W lam (l + m) d)) := by
  classical
  let μ := probeProductMeasure W hlam l
  let c (e : Fin (d + 1)) := endpointMass W lam m (d - e.val) / endpointMass W lam (l + m) d
  have hc (e : Fin (d + 1)) : 0 ≤ c e := div_nonneg (endpointMass_nonneg W hlam _ _) (endpointMass_nonneg W hlam _ _)
  let F (e : Fin (d + 1)) (x : Fin l → ℕ) := (endpointFiber l e.val).indicator (fun _ => ENNReal.ofReal (c e)) x
  have hEq (x : Fin l → ℕ) : ENNReal.ofReal (bridgePrefixWeight W lam l m d (∑ i, x i)) = ∑ e, F e x := by
    let s := ∑ i, x i
    by_cases hs : s ≤ d
    · let e : Fin (d + 1) := ⟨s, Nat.lt_succ_of_le hs⟩
      rw [Finset.sum_eq_single e (fun e' _ hn => ?_) (by simp)]
      · have he₀ : x ∈ endpointFiber l e.val := rfl
        dsimp only [F]
        rw [indicator_of_mem he₀, bridgePrefixWeight, if_pos hs]
      · apply indicator_of_notMem
        intro he'
        have he'' : s = e'.val := he'
        exact hn (Fin.ext he''.symm)
    · rw [bridgePrefixWeight, if_neg hs, ENNReal.ofReal_zero]
      symm
      apply Finset.sum_eq_zero
      intro e _
      apply indicator_of_notMem
      intro he
      have he' : s = e.val := he
      exact hs (he'.trans_le (Nat.le_of_lt_succ e.isLt))
  simp_rw [hEq]
  rw [lintegral_finsetSum _ fun e _ => measurable_of_countable _]
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => mul_nonneg (endpointEventMass_nonneg W hlam _ _ _) (hc e))]
  apply Finset.sum_congr rfl
  intro e _
  have hMeas : MeasurableSet (endpointFiber l e.val) := MeasurableSet.of_discrete
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  change (∫⁻ x in A, (endpointFiber l e.val).indicator (fun _ => ENNReal.ofReal (c e)) x ∂μ) = _
  rw [lintegral_indicator hMeas, Measure.restrict_restrict hMeas, inter_comm, lintegral_const,
    Measure.restrict_apply_univ]
  have hE : μ.real (A ∩ endpointFiber l e.val) = endpointEventMass W lam l e.val A :=
    probeProductMeasure_endpointEventMass W hlam l e.val A
  rw [← hE, Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change _ = μ (A ∩ endpointFiber l e.val) * ENNReal.ofReal (c e)
  exact mul_comm _ _

/-- The conditional measure of a prefix is the unconditioned product measure reweighted by its likelihood. -/
theorem scalarBridgeMeasure_map_prefix (W : Weights) {lam : ℝ} (hlam : 0 < lam) (l m d : ℕ)
    (hn : 0 < l + m) :
    (scalarBridgeMeasure W hlam (l + m) d).map (fun x i => x (Fin.castAdd m i)) =
      (probeProductMeasure W hlam l).withDensity (fun x =>
        ENNReal.ofReal (bridgePrefixWeight W lam l m d (∑ i, x i))) := by
  letI : IsProbabilityMeasure (scalarBridgeMeasure W hlam (l + m) d) := scalarBridgeMeasure_isProbability W hlam hn d
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA, withDensity_apply _ hA, lintegral_bridgePrefixWeight W hlam,
    ← scalarBridgeProbability_prefix_eq_density W lam, ← scalarBridgeMeasure_real_apply W hlam,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

/-- At time one the scaled interpolant is the standardized cumulative displacement. -/
theorem scaledProbePath_unitTimeOne (W : Weights) (lam : ℝ) {n : ℕ} (x : Fin n → ℕ) :
    scaledProbePath W lam x unitTimeOne = standardizedEndpoint W lam n (∑ i, x i) := by
  unfold scaledProbePath walkInterpolation standardizedEndpoint probeBlockScale
  simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sum_apply, walkInterpolationWeight, ContinuousMap.coe_mk]
  have h (i : Fin n) : clipUnit ((n : ℝ) * (unitTimeOne : ℝ) - (i.val : ℝ)) = 1 := by
    apply clipUnit_of_one_le
    have hI : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    change 1 ≤ (n : ℝ) * 1 - (i.val : ℝ)
    linarith
  simp_rw [h]
  simp only [mul_one, Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end

end SixVertexJams.Probe
