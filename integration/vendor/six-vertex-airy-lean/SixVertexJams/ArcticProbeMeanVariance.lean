import SixVertexJams.ArcticProbeScales

/-!
# Variance and drift of the inhomogeneous probe in arctic coordinates
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Spectral
open scoped Topology

noncomputable section

theorem tendsto_continuumProbeTilt (P : Parameters) {n : ℕ → ℕ} {u : ℕ → ℝ}
    {r : ℝ} (hQ : Tendsto (fun j => probeVerticalScale P (n j) (u j)) atTop atTop) :
    Tendsto (fun j => continuumProbeTilt P (n j) (u j) r) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp hQ).const_mul r
  rw [mul_zero] at h
  refine h.congr fun j => ?_
  rw [continuumProbeTilt_eq_div_vertical, div_eq_mul_inv]
  rfl

theorem probeBlockScale_div_probeVerticalScale (P : Parameters) (n M : ℕ) {u u' : ℝ}
    (hu : 0 < u) (hu' : 0 < u') :
    probeBlockScale P.weights u' M / probeVerticalScale P n u =
    Real.sqrt (2 * ((M : ℝ) / probeTimeScale P n u) *
      (rowVariance ((P.weights.c / P.weights.b) ^ 2) u' /
        rowVariance ((P.weights.c / P.weights.b) ^ 2) u)) := by
  let W := P.weights
  let ρ := probeBlockScale W u' M
  let Q := probeVerticalScale P n u
  let H := probeTimeScale P n u
  let ν (v : ℝ) := rowVariance ((W.c / W.b) ^ 2) v
  have hQ := probeVerticalScale_pos P n hu
  have hH := probeTimeScale_pos P n hu
  have hq := pow_pos (div_pos W.c_pos W.b_pos) (2 : ℕ)
  have hν := rowVariance_pos hq hu
  have hν' := rowVariance_pos hq hu'
  have hEq : ν u * H = 2 * Q ^ 2 := variance_mul_probeTimeScale P n hu
  have hScale : ν u * H / 2 = Q ^ 2 := by linarith only [hEq]
  have hρ : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hρ' : ρ ^ 2 = ν u' * (M : ℝ) := by
    change (Real.sqrt (ν u') * Real.sqrt (M : ℝ)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hν'.le, Real.sq_sqrt (Nat.cast_nonneg _)]
  change ρ / Q = Real.sqrt (2 * (M / H) * (ν u' / ν u))
  rw [← Real.sqrt_sq (div_nonneg hρ hQ.le), div_pow, hρ', ← hScale]
  congr 1
  field_simp [hν.ne', hH.ne']

theorem tendsto_probeBlockScale_div_probeVerticalScale (P : Parameters)
    (n M : ℕ → ℕ) (u u' : ℕ → ℝ) (hu : ∀ j, 0 < u j) (hu' : ∀ j, 0 < u' j)
    {v S : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v)) (hU' : Tendsto u' atTop (𝓝 v))
    (hM : Tendsto (fun j => (M j : ℝ) / probeTimeScale P (n j) (u j)) atTop (𝓝 S)) :
    Tendsto (fun j => probeBlockScale P.weights (u' j) (M j) / probeVerticalScale P (n j) (u j))
      atTop (𝓝 (Real.sqrt (2 * S))) := by
  let W := P.weights
  let ν := rowVariance ((W.c / W.b) ^ 2)
  have hq := pow_pos (div_pos W.c_pos W.b_pos) (2 : ℕ)
  have hV := (differentiableAt_rowVariance hq hv).continuousAt
  have hR := (hV.tendsto.comp hU').div (hV.tendsto.comp hU) (rowVariance_pos hq hv).ne'
  change Tendsto (fun j => ν (u' j) / ν (u j)) atTop (𝓝 (ν v / ν v)) at hR
  rw [div_self (rowVariance_pos hq hv).ne'] at hR
  have h := ((hM.const_mul 2).mul hR).sqrt
  rw [mul_one] at h
  exact h.congr fun j => (probeBlockScale_div_probeVerticalScale P (n j) (M j) (hu j) (hu' j)).symm

/-- The mean correction of the left half, after normalization, converges
to the coefficient (2r) of the negative-time drift. -/
theorem tendsto_probeMeanDrift (P : Parameters) (n : ℕ → ℕ) (u : ℕ → ℝ)
    (hu : ∀ j, 0 < u j) {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hV : Tendsto u atTop (𝓝 v))
    (hQ : Tendsto (fun j => probeVerticalScale P (n j) (u j)) atTop atTop) :
    Tendsto (fun j =>
        (stepMean P.weights (u j) - stepMean P.weights (u j + continuumProbeTilt P (n j) (u j) r)) *
        probeTimeScale P (n j) (u j) / probeVerticalScale P (n j) (u j))
      atTop (𝓝 (2 * r)) := by
  let W := P.weights
  let k (j : ℕ) := continuumProbeTilt P (n j) (u j) r
  let Q (j : ℕ) := probeVerticalScale P (n j) (u j)
  let H (j : ℕ) := probeTimeScale P (n j) (u j)
  let ν := rowVariance ((W.c / W.b) ^ 2)
  have hk (j : ℕ) : 0 < k j := continuumProbeTilt_pos P _ (hu j) hr
  have hK : Tendsto k atTop (𝓝 0) := tendsto_continuumProbeTilt P hQ
  have hB : Tendsto (fun j => u j + k j) atTop (𝓝 v) := by simpa only [add_zero] using hV.add hK
  have hM (j : ℕ) : ∃ ξ ∈ Ioo (u j) (u j + k j),
      -ν ξ = (stepMean W (u j + k j) - stepMean W (u j)) / k j := by
    have hlt : u j < u j + k j := lt_add_of_pos_right _ (hk j)
    obtain ⟨c, hc, hC⟩ := exists_hasDerivAt_eq_slope (stepMean W) (fun ξ => -ν ξ) hlt
      (fun _ h => (hasDerivAt_stepMean W ((hu j).trans_le h.1)).continuousAt.continuousWithinAt)
      (fun _ h => hasDerivAt_stepMean W ((hu j).trans h.1))
    refine ⟨c, hc, ?_⟩
    simpa only [add_sub_cancel_left] using hC
  choose ξ hξ hξ' using hM
  have hξT : Tendsto ξ atTop (𝓝 v) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hV hB (fun j => (hξ j).1.le) (fun j => (hξ j).2.le)
  have hq := pow_pos (div_pos W.c_pos W.b_pos) (2 : ℕ)
  have hC := (differentiableAt_rowVariance hq hv).continuousAt
  have hR := (hC.tendsto.comp hξT).div (hC.tendsto.comp hV) (rowVariance_pos hq hv).ne'
  change Tendsto (fun j => ν (ξ j) / ν (u j)) atTop (𝓝 (ν v / ν v)) at hR
  rw [div_self (rowVariance_pos hq hv).ne'] at hR
  have hrT := hR.const_mul (2 * r)
  rw [mul_one] at hrT
  refine hrT.congr fun j => ?_
  have hD : stepMean W (u j) - stepMean W (u j + k j) = ν (ξ j) * k j := by
    have h := (eq_div_iff (hk j).ne').mp (hξ' j)
    linarith only [h]
  have hScale : ν (u j) * H j = 2 * Q j ^ 2 := variance_mul_probeTimeScale P _ (hu j)
  have hR' : H j = (2 * Q j ^ 2) / ν (u j) :=
    (eq_div_iff (rowVariance_pos hq (hu j)).ne').mpr (by simpa only [mul_comm] using hScale)
  have hTilt : k j = r / Q j := continuumProbeTilt_eq_div_vertical P _ _ _
  have hQ' : 0 < Q j := probeVerticalScale_pos P _ (hu j)
  change 2 * r * (ν (ξ j) / ν (u j)) =
    (stepMean W (u j) - stepMean W (u j + k j)) * H j / Q j
  rw [hD, hR', hTilt]
  field_simp [hQ'.ne', (rowVariance_pos hq (hu j)).ne']

end

end SixVertexJams.Probe
