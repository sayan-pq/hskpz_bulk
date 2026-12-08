import SixVertexJams.ProbeWindowSequence
import SixVertexJams.JointProbeMoments

/-!
# Uniform probe moments at the manuscript's arctic scales
-/

namespace SixVertexJams.Probe

open Set Filter Spectral MeasureTheory
open scoped ENNReal Topology

noncomputable section

theorem probeTimeScale_eq_cubeRootSq (P : Parameters) (n : ℕ) (u : ℝ) :
    probeTimeScale P n u = arcticTimeScale P u * ((n + 1 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  simp only [probeTimeScale, Nat.cast_add, Nat.cast_one]
  rw [show (2 / 3 : ℝ) = (1 / 3 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_mul_natCast (by positivity)]

private theorem abs_rawProbeTime_eq_arctic (P : Parameters) (n j : ℕ) {u : ℝ} (hu : 0 < u) :
    |((j : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) / ((n + 1 : ℝ) ^ (1 / 3 : ℝ)) ^ 2| =
      arcticTimeScale P u * |probeGridTime (probeTimeScale P n u) (probeRowCenter P n u) j| := by
  have hτ := arcticTimeScale_pos P hu
  unfold probeGridTime
  simp only [probeRowCenter, Nat.cast_add, Nat.cast_one, probeTimeScale_eq_cubeRootSq]
  rw [abs_div, abs_div, abs_of_pos (mul_pos hτ (by positivity))]
  rw [abs_of_pos (by positivity : 0 < ((n + 1 : ℝ) ^ (1 / 3 : ℝ)) ^ 2)]
  field_simp

set_option maxHeartbeats 2000000 in
theorem eventually_arcticNormalizedProbe_momentBounds (P : Parameters) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hU : ∀ j, 0 < u j) {v r : ℝ}
    (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) (hr : 0 < r) :
    ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ᶠ j in atTop,
      let n := N j
      let k := continuumProbeTilt P n (u j) r
      let hk := continuumProbeTilt_pos P n (hU j) hr
      let a := arcticProbeAnchor P n (hU j)
      let H := probeTimeScale P n (u j)
      let c := probeRowCenter P n (u j)
      let μ := Configuration.probabilityMeasure P.weights (n + 1)
      let ν := inhomogeneousProbeMeasure P.weights (anchorRowTilt a (u j) k)
        (anchorRowTilt_pos a (hU j) (add_pos (hU j) hk))
      (∀ (S : Finset (Fin (n + 1))) (hS : S.Nonempty),
        (∫⁻ z, ENNReal.ofReal (normalizedProbeIntegrand P (u j) k a S hS z.1 z.2 ^ 2)
          ∂(μ.prod ν)) ≤ ENNReal.ofReal M) ∧
      (∀ (T : ℝ), 0 ≤ T → ∀ (S : Finset (Fin (n + 1))) (hS : S.Nonempty),
        (∀ i ∈ S, T ≤ |probeGridTime H c i.val|) →
        (∫⁻ σ, (normalizedProbeValue P (hU j) k σ S hS) ^ 2 ∂μ) ≤
          ENNReal.ofReal (M * Real.exp (-d * T ^ 2))) := by
  let a₀ := v / 2
  let b₀ := v + 1
  let p := r / arcticPhaseScale P v
  let τ := arcticTimeScale P v / 2
  have ha₀ : 0 < a₀ := half_pos hv
  have hab : a₀ ≤ b₀ := by dsimp [a₀, b₀]; linarith
  have hp : 0 < p := div_pos hr (arcticPhaseScale_pos P hv)
  have hτ : 0 < τ := half_pos (arcticTimeScale_pos P hv)
  have hr₀ : 0 < p / 2 := half_pos hp
  have hrr : p / 2 ≤ p + 1 := by linarith
  obtain ⟨Q₁, K₁, d₁, _, hK₁, _, hJoint⟩ :=
    exists_normalizedProbeIntegrand_window_secondMoment P ha₀ hab hr₀ hrr
  obtain ⟨Q₂, K₂, d₂, _, hK₂, hd₂, hMarginal⟩ :=
    exists_normalizedProbe_window_secondMoment P ha₀ hab hr₀ hrr
  refine ⟨max K₁ K₂, d₂ * τ ^ 2, hK₁.trans_le (le_max_left _ _), by positivity, ?_⟩
  let q (j : ℕ) := (N j + 1 : ℝ) ^ (1 / 3 : ℝ)
  let k (j : ℕ) := continuumProbeTilt P (N j) (u j) r
  have hComp : ∀ᶠ j in atTop, u j ∈ Icc a₀ b₀ :=
    hu (Icc_mem_nhds (by dsimp [a₀]; linarith) (by dsimp [b₀]; linarith))
  have hk := tendsto_continuumProbeTilt P (r := r) (tendsto_probe_scales P N hN u hv hu).1
  have huk : Tendsto (fun j => u j + k j) atTop (𝓝 v) := by simpa using hu.add hk
  have hComp' : ∀ᶠ j in atTop, (u j + k j) ∈ Icc (a₀ / 2) (b₀ + 1) :=
    huk (Icc_mem_nhds (by dsimp [a₀]; linarith) (by dsimp [b₀]; linarith))
  have hScaled (j : ℕ) : k j * q j = r / arcticPhaseScale P (u j) := by
    have hq : 0 < q j := by dsimp [q]; positivity
    have hχ := arcticPhaseScale_pos P (hU j)
    unfold k continuumProbeTilt
    change r / (arcticPhaseScale P (u j) * q j) * q j = _
    field_simp
  have hS : Tendsto (fun j => k j * q j) atTop (𝓝 p) := by
    simp only [hScaled]
    exact tendsto_const_nhds.div ((continuousAt_arcticPhaseScale P hv).tendsto.comp hu)
      (arcticPhaseScale_pos P hv).ne'
  have hp' : ∀ᶠ j in atTop, k j * q j ∈ Icc (p / 2) (p + 1) :=
    hS (Icc_mem_nhds (by linarith) (by linarith))
  have hτ' : ∀ᶠ j in atTop, τ ≤ arcticTimeScale P (u j) :=
    (((continuousAt_arcticTimeScale P hv).tendsto.comp hu).eventually_const_lt
      (half_lt_self (arcticTimeScale_pos P hv))).mono fun _ h => h.le
  filter_upwards [hComp, hComp', hp', hτ', (tendsto_probeCubeRoot hN).eventually_ge_atTop (max Q₁ Q₂)]
    with j hj hj' hjK hjτ hjQ
  intro n k' hk' a H c μ ν
  have ha := arcticProbeAnchor_offset_mem P n (hU j)
  simp only [probeRowCenter, Nat.cast_add, Nat.cast_one] at ha
  refine ⟨?_, ?_⟩
  · intro S hS
    have h := hJoint n (u j) k' 0 hj hj' le_rfl ((le_max_left _ _).trans hjQ)
      hjK.1 hjK.2 a ha.1 ha.2 S hS (fun i _ => abs_nonneg _)
    dsimp only at h
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero, mul_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · intro T hT S hS hOut
    have hRaw (i : Fin (n + 1)) (hi : i ∈ S) :
        τ * T ≤ |((i.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P (u j)) / q j ^ 2| := by
      rw [abs_rawProbeTime_eq_arctic P n i.val (hU j)]
      exact (mul_le_mul_of_nonneg_right hjτ hT).trans
        (mul_le_mul_of_nonneg_left (hOut i hi) (arcticTimeScale_pos P (hU j)).le)
    have h := hMarginal n (u j) k' (τ * T) hj hj' (mul_nonneg hτ.le hT)
      ((le_max_right _ _).trans hjQ) hjK.1 hjK.2 a ha.1 ha.2 S hS hRaw
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_pow, ← mul_assoc]
    rw [show -d₂ * τ ^ 2 * T ^ 2 = -(d₂ * τ ^ 2) * T ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

end

end SixVertexJams.Probe
