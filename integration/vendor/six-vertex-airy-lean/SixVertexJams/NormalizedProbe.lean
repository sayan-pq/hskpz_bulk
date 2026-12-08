import SixVertexJams.TangentProbeBounds
import SixVertexJams.ProbeAnchorTilt

/-!
# The normalized anchored rejection transform

The exact exponent of (6.5) is expressed in terms of the centered phase
and the anchor discretization error. The identity is valid for signed
probe parameters and every nonempty set of entry cuts.
-/

namespace SixVertexJams.Probe

open MeasureTheory Set Spectral ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

theorem inhomogeneousProbeMeasure_independent (W : Weights) {N : ℕ} (u : Fin N → ℝ)
    (hu : ∀ i, 0 < u i) : iIndepFun (fun i (x : Fin N → ℕ) => x i) (inhomogeneousProbeMeasure W u hu) := by
  exact iIndepFun_pi (μ := fun i => (stepPMF W (hu i)).toMeasure) (X := fun _ => id)
    (fun _ => measurable_id.aemeasurable)

theorem inhomogeneousProbeMeasure_evaluation (W : Weights) {N : ℕ} (u : Fin N → ℝ)
    (hu : ∀ i, 0 < u i) (i : Fin N) :
    IdentDistrib (fun x : Fin N → ℕ => x i) id (inhomogeneousProbeMeasure W u hu)
      (stepPMF W (hu i)).toMeasure := by
  have hm := measurePreserving_eval (fun j => (stepPMF W (hu j)).toMeasure) i
  exact ⟨hm.measurable.aemeasurable, measurable_id.aemeasurable,
    hm.map_eq.trans (Measure.map_id).symm⟩

def probeScaledHeight (P : Parameters) {n : ℕ} (u Q : ℝ) (σ : Configuration (n + 1))
    (j : Fin (n + 1)) : ℝ :=
  ((exitPosition σ j : ℝ) - discreteArcticTangent P n u j.val) / Q

def probeScaledIncrement (W : Weights) {n : ℕ} (u Q : ℝ) (a : Fin (n + 1))
    (x : Fin (n + 1) → ℕ) (j : Fin (n + 1)) : ℝ :=
  (((Walk.ofSteps x).displacement j.castSucc : ℝ) - ((Walk.ofSteps x).displacement a.castSucc : ℝ) -
    stepMean W u * ((j.val : ℝ) - a.val)) / Q

def probeScaledMaximum (P : Parameters) {n : ℕ} (u Q : ℝ) (σ : Configuration (n + 1))
    (a : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hS : S.Nonempty) (x : Fin (n + 1) → ℕ) : ℝ :=
  (anchoredProbeMaximum σ a S hS x - discreteArcticTangent P n u a.val) / Q

theorem discreteArcticTangent_sub (P : Parameters) (n : ℕ) (u a b : ℝ) :
    discreteArcticTangent P n u b - discreteArcticTangent P n u a = stepMean P.weights u * (b - a) := by
  unfold discreteArcticTangent
  ring

theorem probeScaledMaximum_eq_sup (P : Parameters) {n : ℕ} (u : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (σ : Configuration (n + 1)) (a : Fin (n + 1)) (S : Finset (Fin (n + 1)))
    (hS : S.Nonempty) (x : Fin (n + 1) → ℕ) :
    probeScaledMaximum P u Q σ a S hS x = S.sup' hS (fun j =>
      probeScaledHeight P u Q σ j - probeScaledIncrement P.weights u Q a x j) := by
  let T := discreteArcticTangent P n u
  let w := Walk.ofSteps x
  let c (j : Fin (n + 1)) : ℤ := ((n + 1 : ℕ) : ℤ) - exitPosition σ j + w.displacement j.castSucc
  have hForm (j : Fin (n + 1)) :
      probeScaledHeight P u Q σ j - probeScaledIncrement P.weights u Q a x j =
        ((n + 1 : ℝ) - (c j : ℝ) + (w.displacement a.castSucc : ℝ) - T a.val) / Q := by
    unfold probeScaledHeight probeScaledIncrement
    rw [← sub_div]
    congr 1
    push_cast [c]
    have h := discreteArcticTangent_sub P n u a.val j.val
    unfold w T
    linarith only [h]
  let C := restrictedContact σ w S hS
  change ((n + 1 : ℝ) - (C : ℝ) + (w.displacement a.castSucc : ℝ) - T a.val) / Q = _
  apply le_antisymm
  · obtain ⟨j, hj, h⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image c) (hS.image c))
    have hc : c j = C := h
    have h := Finset.le_sup' (s := S) (fun j => probeScaledHeight P u Q σ j -
      probeScaledIncrement P.weights u Q a x j) hj
    rwa [hForm, hc] at h
  · apply Finset.sup'_le
    intro j hj
    have hc : C ≤ c j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hc' : (C : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc
    rw [hForm]
    exact div_le_div_of_nonneg_right (by linarith only [hc']) hQ.le

def probeNormalizationExponent (P : Parameters) (n : ℕ) (u k anchor : ℝ) : ℝ :=
  -(n + 1 : ℝ) * arcticPhaseIncrement P u k -
    ((n + 1 : ℝ) * curveHeightAtTilt P u - anchor) *
      (stepLogTransform P.weights u k + k * stepMean P.weights u)

theorem probeNormalizationExponent_eq (P : Parameters) (n : ℕ) (u k anchor : ℝ) :
    probeNormalizationExponent P n u k anchor =
      -(n + 1 : ℝ) * arcticRejectionRate P u k - k * (n + 1 : ℝ) +
        anchor * stepLogTransform P.weights u k + k * discreteArcticTangent P n u anchor := by
  unfold probeNormalizationExponent arcticPhaseIncrement arcticPhase phase discreteArcticTangent
    arcticRejectionRate stepLogTransform
  rw [rowFreeEnergy_eq_rowEnergy]
  ring

/-- The finite normalized identity in (6.5) for arbitrary signed tilt. -/
theorem normalizedUncappedMaximumTransform (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    {u k Q : ℝ} (hu : 0 < u) (huk : 0 < u + k) (hQ : 0 < Q) (a : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    ENNReal.ofReal (Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P u k)) *
      uncappedMaximumTransform σ P.weights hu k S hS =
      ENNReal.ofReal (Real.exp (probeNormalizationExponent P n u k a.val)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (k * Q * probeScaledMaximum P u Q σ a S hS x))
          ∂(inhomogeneousProbeMeasure P.weights (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk)) := by
  let T := discreteArcticTangent P n u a.val
  have hF (x : Fin (n + 1) → ℕ) : ENNReal.ofReal (Real.exp (k * anchoredProbeMaximum σ a S hS x)) =
      ENNReal.ofReal (Real.exp (k * T)) *
        ENNReal.ofReal (Real.exp (k * Q * probeScaledMaximum P u Q σ a S hS x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    dsimp only [probeScaledMaximum, T]
    field_simp
    ring
  rw [uncappedMaximumTransform_eq_tilted σ P.weights hu huk a S hS, probeNormalizationExponent_eq]
  simp_rw [hF]
  have hMeas : Measurable (fun x : Fin (n + 1) → ℕ =>
      ENNReal.ofReal (Real.exp (k * Q * probeScaledMaximum P u Q σ a S hS x))) := measurable_of_countable _
  rw [lintegral_const_mul _ hMeas, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 3
  dsimp only [T]
  ring

end

end SixVertexJams.Probe
