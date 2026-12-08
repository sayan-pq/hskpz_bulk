import SixVertexJams.PositiveProbeLocalization

/-!
# Normalization of the continuum-scale probe

The cubic phase leaves the factor `exp (-r³ / 3)` in (6.5), uniformly
for the tangent parameters in a compact interval.
-/

namespace SixVertexJams.Probe

open Set Filter Spectral
open scoped Topology

noncomputable section

/-- The probe parameter used in (6.5). -/
def continuumProbeTilt (P : Parameters) (n : ℕ) (u r : ℝ) : ℝ :=
  r / (arcticPhaseScale P u * (n + 1 : ℝ) ^ (1 / 3 : ℝ))

theorem continuumProbeTilt_pos (P : Parameters) (n : ℕ) {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    0 < continuumProbeTilt P n u r := by
  unfold continuumProbeTilt
  exact div_pos hr (mul_pos (arcticPhaseScale_pos P hu) (by positivity))

theorem probeNormalizationExponent_uniform_scaling (P : Parameters) {a b r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) :
    ∃ Q₀ C : ℝ, 1 ≤ Q₀ ∧ 0 < C ∧ ∀ (n : ℕ) (u : ℝ), u ∈ Icc a b →
      let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
      Q₀ ≤ Q → ∀ anchor : Fin (n + 1),
      0 ≤ (n + 1 : ℝ) * curveHeightAtTilt P u - anchor.val →
      (n + 1 : ℝ) * curveHeightAtTilt P u - anchor.val ≤ 1 →
      |probeNormalizationExponent P n u (continuumProbeTilt P n u r) anchor.val + r ^ 3 / 3| ≤ C / Q := by
  obtain ⟨D, δ, hD, hδ, hTaylor⟩ := arcticPhase_uniform_expansion P ha hab
  obtain ⟨E, hE, hLog⟩ := exists_stepCenteredLogMGF_bound P.weights (b := b) ha
  have hχ : ContinuousOn (arcticPhaseScale P) (Icc a b) := fun u hu =>
    (continuousAt_arcticPhaseScale P (ha.trans_le hu.1)).continuousWithinAt
  obtain ⟨u₀, hu₀, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hχ
  let c := arcticPhaseScale P u₀
  have hc : 0 < c := arcticPhaseScale_pos P (ha.trans_le hu₀.1)
  let p := r / c
  have hp : 0 < p := div_pos hr hc
  let A := min δ (a / 2)
  have hA : 0 < A := lt_min hδ (half_pos ha)
  let Q₀ := max 1 (p / A)
  let C := D * p ^ 4 + E * p ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨Q₀, C, le_max_left _ _, hC, ?_⟩
  intro n u hu Q hQ anchor he₀ he₁
  let N : ℝ := n + 1
  have hQ₁ : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQp : 0 < Q := zero_lt_one.trans_le hQ₁
  have hQ3 : Q ^ 3 = N := by
    have h := pow_one_third_mul (show 0 ≤ N by dsimp [N]; positivity) 3
    norm_num at h
    exact h
  let χ := arcticPhaseScale P u
  have hχp : 0 < χ := arcticPhaseScale_pos P (ha.trans_le hu.1)
  have hχc : c ≤ χ := hMin hu
  let k := continuumProbeTilt P n u r
  have hk : 0 < k := continuumProbeTilt_pos P n (ha.trans_le hu.1) hr
  have hkp : k ≤ p / Q := by
    change r / (χ * Q) ≤ (r / c) / Q
    rw [div_div]
    exact div_le_div_of_nonneg_left hr.le (mul_pos hc hQp) (mul_le_mul_of_nonneg_right hχc hQp.le)
  have hks : k ≤ A := hkp.trans ((div_le_iff₀ hQp).mpr (by
    have h := (div_le_iff₀ hA).mp ((le_max_right _ _).trans hQ)
    rwa [mul_comm] at h))
  have hPhase := (hTaylor u hu k (by rw [abs_of_pos hk]; exact hks.trans (min_le_left _ _))).1
  rw [abs_of_pos hk] at hPhase
  have hRow := hLog u hu (-k) (by rw [abs_neg, abs_of_pos hk]; exact hks.trans (min_le_right _ _))
  rw [stepCenteredLogMGF, sub_neg_eq_add, ← stepLogTransform, neg_mul, sub_neg_eq_add, neg_sq] at hRow
  let d := N * curveHeightAtTilt P u - anchor.val
  have hd₀ : 0 ≤ d := he₀
  have hd₁ : d ≤ 1 := he₁
  have hCube : N * (χ ^ 3 * k ^ 3 / 3) = r ^ 3 / 3 := by
    rw [← hQ3]
    change Q ^ 3 * (χ ^ 3 * (r / (χ * Q)) ^ 3 / 3) = r ^ 3 / 3
    field_simp
  have hPhase' : N * |arcticPhaseIncrement P u k - χ ^ 3 * k ^ 3 / 3| ≤ D * p ^ 4 / Q := by
    have hN : 0 ≤ N := by dsimp [N]; positivity
    apply (mul_le_mul_of_nonneg_left hPhase hN).trans
    have hPow : k ^ 4 ≤ (p / Q) ^ 4 := by gcongr
    calc
      N * (D * k ^ 4) ≤ N * (D * (p / Q) ^ 4) := by gcongr
      _ = _ := by rw [← hQ3]; field_simp
  have hRow' : d * |stepLogTransform P.weights u k + k * stepMean P.weights u| ≤ E * p ^ 2 / Q := by
    have hQinv : 0 ≤ 1 / Q := by positivity
    have hQinv1 : 1 / Q ≤ 1 := (div_le_one hQp).mpr hQ₁
    have hPow : k ^ 2 ≤ (p / Q) ^ 2 := by gcongr
    calc
      _ ≤ E * k ^ 2 := (mul_le_of_le_one_left (abs_nonneg _) hd₁).trans hRow
      _ ≤ E * (p / Q) ^ 2 := mul_le_mul_of_nonneg_left hPow hE.le
      _ = (E * p ^ 2 / Q) * (1 / Q) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hQinv1
  have he : probeNormalizationExponent P n u k anchor.val + r ^ 3 / 3 =
      -N * (arcticPhaseIncrement P u k - χ ^ 3 * k ^ 3 / 3) -
        d * (stepLogTransform P.weights u k + k * stepMean P.weights u) := by
    rw [← hCube]
    change -N * arcticPhaseIncrement P u k - d * (stepLogTransform P.weights u k + k * stepMean P.weights u) +
      N * (χ ^ 3 * k ^ 3 / 3) = _
    ring
  change |probeNormalizationExponent P n u k anchor.val + r ^ 3 / 3| ≤ C / Q
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ N by dsimp [N]; positivity), abs_of_nonneg hd₀]
  change _ ≤ (D * p ^ 4 + E * p ^ 2) / Q
  rw [add_div]
  exact add_le_add hPhase' hRow'

end

end SixVertexJams.Probe
