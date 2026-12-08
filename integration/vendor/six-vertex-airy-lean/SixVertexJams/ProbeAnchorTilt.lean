import AHMeasureCompat
import SixVertexJams.ProbeHeatKernel
import SixVertexJams.ProbeBounds

/-!
# Tilting the probe before an anchor row

The exact product change of measure used in (5.4) and (6.5) on the
uncapped walk.
-/

namespace SixVertexJams.Probe

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

def inhomogeneousProbeMeasure (W : Weights) {N : ℕ} (u : Fin N → ℝ)
    (hu : ∀ i, 0 < u i) : Measure (Fin N → ℕ) :=
  Measure.pi (fun i => (stepPMF W (hu i)).toMeasure)

instance inhomogeneousProbeMeasure_isProbability (W : Weights) {N : ℕ} (u : Fin N → ℝ)
    (hu : ∀ i, 0 < u i) : IsProbabilityMeasure (inhomogeneousProbeMeasure W u hu) := by
  unfold inhomogeneousProbeMeasure
  infer_instance

theorem inhomogeneousProbeMeasure_singleton (W : Weights) {N : ℕ} (u : Fin N → ℝ)
    (hu : ∀ i, 0 < u i) (x : Fin N → ℕ) :
    inhomogeneousProbeMeasure W u hu {x} = ENNReal.ofReal (∏ i, stepMass W (u i) (x i)) := by
  have hSet : ({x} : Set (Fin N → ℕ)) = Set.pi Set.univ (fun i => ({x i} : Set ℕ)) := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h => congrFun h, funext⟩
  rw [hSet, inhomogeneousProbeMeasure, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg]
  · simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply]
  · exact fun i _ => (stepMass_pos W (hu i) _).le

theorem inhomogeneousProbeMeasure_constant (W : Weights) {N : ℕ} {u : ℝ} (hu : 0 < u) :
    inhomogeneousProbeMeasure W (fun _ : Fin N => u) (fun _ => hu) = probeProductMeasure W hu N :=
  rfl

/-- Change the tilt on the increments strictly before the anchor. -/
def anchorRowTilt {N : ℕ} (a : Fin N) (u k : ℝ) (i : Fin N) : ℝ :=
  if i < a then u + k else u

theorem anchorRowTilt_pos {N : ℕ} (a : Fin N) {u k : ℝ} (hu : 0 < u) (huk : 0 < u + k) :
    ∀ i, 0 < anchorRowTilt a u k i := by
  intro i
  unfold anchorRowTilt
  split_ifs
  · exact huk
  · exact hu

theorem product_stepMass_anchorRowTilt (W : Weights) {N : ℕ} (a : Fin N) {u k : ℝ}
    (hu : 0 < u) (huk : 0 < u + k) (x : Fin N → ℕ) :
    (∏ i, stepMass W (anchorRowTilt a u k i) (x i)) =
      Real.exp (-k * ((Walk.ofSteps x).displacement a.castSucc : ℝ) -
        (a.val : ℝ) * stepLogTransform W u k) * ∏ i, stepMass W u (x i) := by
  let R (i : Fin N) := Real.exp (-k * (x i : ℝ) - stepLogTransform W u k)
  have h (i : Fin N) : stepMass W (anchorRowTilt a u k i) (x i) =
      (if i < a then R i else 1) * stepMass W u (x i) := by
    by_cases hi : i < a
    · rw [anchorRowTilt, if_pos hi, if_pos hi]
      exact stepMass_exponentialFamily W hu huk _
    · simp [anchorRowTilt, hi]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
  have hSet : (Finset.univ.filter fun i : Fin N => i < a) = Finset.Iio a := by ext i; simp
  rw [hSet]
  congr 1
  unfold R
  rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Fin.card_Iio, Walk.ofSteps_castSucc]
  push_cast
  rfl

/-- Exact anchor tilt, valid for every nonnegative path functional. -/
theorem lintegral_probe_anchorTilt (W : Weights) {N : ℕ} (a : Fin N) {u k : ℝ}
    (hu : 0 < u) (huk : 0 < u + k) (f : (Fin N → ℕ) → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-k * ((Walk.ofSteps x).displacement a.castSucc : ℝ))) * f x
      ∂(probeProductMeasure W hu N)) =
    ENNReal.ofReal (Real.exp ((a.val : ℝ) * stepLogTransform W u k)) *
      ∫⁻ x, f x ∂(inhomogeneousProbeMeasure W (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk)) := by
  rw [lintegral_countable', lintegral_countable', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  rw [inhomogeneousProbeMeasure_singleton, product_stepMass_anchorRowTilt W a hu huk,
    ← inhomogeneousProbeMeasure_constant W hu, inhomogeneousProbeMeasure_singleton]
  let p := ∏ i, stepMass W u (x i)
  let d := -k * ((Walk.ofSteps x).displacement a.castSucc : ℝ)
  let z := (a.val : ℝ) * stepLogTransform W u k
  change (ENNReal.ofReal (Real.exp d) * f x) * ENNReal.ofReal p =
    ENNReal.ofReal (Real.exp z) * (f x * ENNReal.ofReal (Real.exp (d - z) * p))
  rw [ENNReal.ofReal_mul (Real.exp_nonneg (d - z)), show Real.exp d = Real.exp z * Real.exp (d - z) by
    rw [← Real.exp_add]; congr 1; ring, ENNReal.ofReal_mul (Real.exp_nonneg z)]
  ac_rfl

theorem cappedStepMeasure_singleton (W : Weights) {u : ℝ} (hu : 0 < u) (N : ℕ) (d : Fin (N + 2)) :
    (stepPMF W hu).toMeasure ((Walk.capStep N) ⁻¹' {d}) = ENNReal.ofReal (cappedStepMass W u N d) := by
  classical
  let f (x : ℕ) := if Walk.capStep N x = d then stepMass W u x else 0
  have hf (x : ℕ) : 0 ≤ f x := by
    dsimp only [f]
    split_ifs
    · exact (stepMass_pos W hu x).le
    · exact le_rfl
  have hfs : Summable f := Summable.of_nonneg_of_le hf (fun x => by
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact (stepMass_pos W hu x).le) (hasSum_stepMass W hu).summable
  rw [cappedStepMass_eq_pushforward W hu, ENNReal.ofReal_tsum_of_nonneg hf hfs, PMF.toMeasure_apply_eq_tsum]
  apply tsum_congr
  intro x
  by_cases hx : Walk.capStep N x = d
  · simp [Set.indicator, f, hx]
  · simp [Set.indicator, f, hx]

theorem cappedProbeMeasure_singleton (W : Weights) {u : ℝ} (hu : 0 < u) {N : ℕ}
    (x : Fin N → Fin (N + 2)) :
    ((probeProductMeasure W hu N).map (fun steps i => Walk.capStep N (steps i))) {x} =
      ENNReal.ofReal (cappedWalkMass W u N x) := by
  have hMap : Measurable (fun (steps : Fin N → ℕ) i => Walk.capStep N (steps i)) := measurable_of_countable _
  have hSet : (fun (steps : Fin N → ℕ) i => Walk.capStep N (steps i)) ⁻¹' ({x} : Set (Fin N → Fin (N + 2))) =
      Set.pi Set.univ (fun i => (Walk.capStep N) ⁻¹' ({x i} : Set (Fin (N + 2)))) := by
    ext steps
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h i => congrFun h i, funext⟩
  rw [Measure.map_apply hMap (measurableSet_singleton _), hSet, probeProductMeasure, Measure.pi_pi, cappedWalkMass,
    ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ => cappedStepMeasure_singleton W hu N (x i)
  · intro i _
    exact cappedStepMass_nonneg W hu N (x i)

/-- Restricted maximum transform on the actual uncapped increments. -/
def uncappedMaximumTransform {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    {u : ℝ} (hu : 0 < u) (k : ℝ) (S : Finset (Fin (n + 1))) (hS : S.Nonempty) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-k * (restrictedContact σ (Walk.ofSteps x) S hS : ℝ)))
    ∂(probeProductMeasure W hu (n + 1))

/-- The full maximum is unchanged by clipping after the width has been exceeded. -/
theorem fullUncappedMaximumTransform_eq {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    {u : ℝ} (hu : 0 < u) (k : ℝ) :
    uncappedMaximumTransform σ W hu k Finset.univ Finset.univ_nonempty =
      ENNReal.ofReal (maximumTransform σ W u k Finset.univ Finset.univ_nonempty) := by
  let f (x : Fin (n + 1) → Fin (n + 3)) := ENNReal.ofReal
    (Real.exp (-k * (firstContact σ (Walk.ofSteps fun i => (x i).val) : ℝ)))
  let cap (steps : Fin (n + 1) → ℕ) (i : Fin (n + 1)) := Walk.capStep (n + 1) (steps i)
  have hf : Measurable f := measurable_of_countable _
  have hc : Measurable cap := measurable_of_countable _
  have hContact (x : Walk (n + 1)) : restrictedContact σ x Finset.univ Finset.univ_nonempty = firstContact σ x := by
    refine le_antisymm ?_ (restrictedContact_ge_firstContact σ x _ _)
    have h : ∃ r, firstContact σ x = ((n + 1 : ℕ) : ℤ) - exitPosition σ r + x.displacement r.castSucc :=
      firstContactOffset_attained _ _ _
    obtain ⟨r, hr⟩ := h
    rw [hr, restrictedContact]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  have he (steps : Fin (n + 1) → ℕ) :
      ENNReal.ofReal (Real.exp (-k * (restrictedContact σ (Walk.ofSteps steps) Finset.univ Finset.univ_nonempty : ℝ))) =
        f (cap steps) := by
    rw [hContact, Walk.firstContact_ofSteps_eq_capped σ steps]
  unfold uncappedMaximumTransform
  simp_rw [he]
  rw [← lintegral_map hf hc, lintegral_countable', tsum_fintype, maximumTransform, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro steps _
    rw [show (probeProductMeasure W hu (n + 1)).map cap {steps} =
        ENNReal.ofReal (cappedWalkMass W u (n + 1) steps) from cappedProbeMeasure_singleton W hu steps,
      ENNReal.ofReal_mul (cappedWalkMass_nonneg W hu _ _), mul_comm]
    simp only [f, hContact]
  · exact fun steps _ => mul_nonneg (cappedWalkMass_nonneg W hu _ steps) (Real.exp_nonneg _)

/-- The restricted maximum after subtracting the walk position at the anchor. -/
def anchoredProbeMaximum {n : ℕ} (σ : Configuration (n + 1)) (a : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) (x : Fin (n + 1) → ℕ) : ℝ :=
  (n + 1 : ℝ) - (restrictedContact σ (Walk.ofSteps x) S hS : ℝ) +
    ((Walk.ofSteps x).displacement a.castSucc : ℝ)

/-- Exact maximum-transform change of measure, for each nonempty set of cuts. -/
theorem uncappedMaximumTransform_eq_tilted {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    {u k : ℝ} (hu : 0 < u) (huk : 0 < u + k) (a : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    uncappedMaximumTransform σ W hu k S hS =
      ENNReal.ofReal (Real.exp (-k * (n + 1 : ℝ) + (a.val : ℝ) * stepLogTransform W u k)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (k * anchoredProbeMaximum σ a S hS x))
          ∂(inhomogeneousProbeMeasure W (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk)) := by
  let f (x : Fin (n + 1) → ℕ) := ENNReal.ofReal (Real.exp (k * anchoredProbeMaximum σ a S hS x))
  let A := ENNReal.ofReal (Real.exp (-k * (n + 1 : ℝ)))
  have hf : Measurable (fun x : Fin (n + 1) → ℕ =>
      ENNReal.ofReal (Real.exp (-k * ((Walk.ofSteps x).displacement a.castSucc : ℝ))) * f x) :=
    measurable_of_countable _
  have he (x : Fin (n + 1) → ℕ) :
      ENNReal.ofReal (Real.exp (-k * (restrictedContact σ (Walk.ofSteps x) S hS : ℝ))) =
        A * (ENNReal.ofReal (Real.exp (-k * ((Walk.ofSteps x).displacement a.castSucc : ℝ))) * f x) := by
    dsimp only [A, f, anchoredProbeMaximum]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  unfold uncappedMaximumTransform
  simp_rw [he]
  rw [lintegral_const_mul A hf, lintegral_probe_anchorTilt W a hu huk f, ← mul_assoc]
  dsimp only [A]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]

end

end SixVertexJams.Probe
