import SixVertexJams.ProbeBridgeCompletionGeometry

/-!
# Probability of fluctuations on the terminal interval of a probe bridge
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Brownian
open scoped Topology ENNReal BigOperators

noncomputable section

private theorem walkInterpolation_apply_one {n : ℕ} (z : Fin n → ℝ) :
    walkInterpolation z unitTimeOne = realPrefix z n := by
  unfold walkInterpolation realPrefix
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Fin.isLt, if_true]
  apply Finset.sum_congr rfl
  intro i _
  change z i * clipUnit ((n : ℝ) * 1 - (i.val : ℝ)) = z i
  rw [mul_one, clipUnit_of_one_le, mul_one]
  have h : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  linarith only [h]

private theorem chordPrefix_restrict {n m : ℕ} (hm : m ≤ n) (v : ℝ) (x : Fin n → ℕ)
    {r : ℕ} (hr : r ≤ m) :
    chordPrefix v (fun i : Fin m => x (Fin.castLE hm i)) r = chordPrefix v x r := by
  unfold chordPrefix centeredPrefix
  refine Finset.sum_congr rfl fun i hi => ?_
  have h₁ : i < m := (Finset.mem_range.mp hi).trans_le hr
  simp only [zeroPadded, dif_pos h₁, dif_pos (h₁.trans_le hm)]
  rfl

/-- Agreement of a reverse prefix size (m) with terminal mesh
oscillations on the original walk. -/
theorem scaledProbePath_terminal_le (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    {l m : ℕ} (hm : 0 < m) (x : Fin (l + m) → ℕ) {U : ℝ}
    (hGood : (fun i : Fin m => reverseSteps x (Fin.castLE (Nat.le_add_left m l) i)) ∉
      chordDeviationEvent m (stepMean W lam) U) :
    ∀ s : UnitTime, (l : ℝ) / ((l + m : ℕ) : ℝ) ≤ (s : ℝ) →
      |scaledProbePath W lam x s - scaledProbePath W lam x unitTimeOne| ≤
        U / probeBlockScale W lam (l + m) := by
  let n := l + m
  let v := stepMean W lam
  let z (i : Fin n) := (x i : ℝ) - v
  let ρ := probeBlockScale W lam n
  have hn : 0 < n := by dsimp [n]; omega
  have hρ : 0 < ρ := mul_pos
    (Real.sqrt_pos.mpr (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hlam))
    (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have hB (r : ℕ) (hL : l ≤ r) (hN : r ≤ n) : |realPrefix z r - realPrefix z n| ≤ U := by
    rw [realPrefix_centered_eq_chordPrefix v x hN, realPrefix_centered_eq_chordPrefix v x le_rfl,
      abs_sub_comm, ← chordPrefix_reverse v x hN, ← chordPrefix_restrict (Nat.le_add_left m l) v
        (reverseSteps x) (by dsimp [n]; omega : n - r ≤ m)]
    exact le_of_not_gt fun h => hGood ⟨n - r, by dsimp [n]; omega, h⟩
  intro s hs
  have hl : l < n := by dsimp [n]; omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs' : (l : ℝ) ≤ (n : ℝ) * (s : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hn').mp hs
  let i := meshLocation n hn s
  have hL : l ≤ i.val := le_meshLocation hn s hl hs'
  have hI := meshLocation_spec hn s
  let θ := (n : ℝ) * (s : ℝ) - (i.val : ℝ)
  have hθ : θ ∈ Icc 0 1 := ⟨sub_nonneg.mpr hI.1, by dsimp [θ]; linarith only [hI.2]⟩
  change |ρ⁻¹ * walkInterpolation z s - ρ⁻¹ * walkInterpolation z unitTimeOne| ≤ U / ρ
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hρ), walkInterpolation_apply_one,
    walkInterpolation_apply_cell_convex z s i hI.1 hI.2, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hρ.le)
  exact abs_affine_sub_le _ _ _ _ θ hθ (hB _ hL i.isLt.le) (hB _ (by omega) i.isLt)

private theorem scalarBridgeMeasure_ae_fiber (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    (n d : ℕ) : ∀ᵐ x ∂scalarBridgeMeasure W hlam n d, x ∈ endpointFiber n d := by
  rw [ae_iff]
  change scalarBridgeMeasure W hlam n d (endpointFiber n d)ᶜ = 0
  rw [scalarBridgeMeasure, Measure.smul_apply, Measure.restrict_apply MeasurableSet.of_discrete,
    compl_inter_self, measure_empty, smul_zero]

private theorem scalarBridgeProbability_prefix_le_of_add_eq (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (n l m d : ℕ) (heq : l + m = n) (hn : 0 < n) {U : ℝ} (hU : 0 ≤ U)
    (hEndpoint : ∀ e, endpointMass W lam m e ≤ U) (A : Set (Fin l → ℕ)) :
    scalarBridgeProbability W lam n d
      {x | (fun j => x (Fin.castLE (heq ▸ Nat.le_add_right l m) j)) ∈ A} ≤
      U / endpointMass W lam n d * (probeProductMeasure W hLam l).real A := by
  subst n
  exact scalarBridgeProbability_prefix_le W hLam l m d hn hU hEndpoint A

/-- Uniform domination of the terminal interpolation error by the free walk. -/
theorem scalarBridge_completion_error_le (W : Weights) {lam : ℝ} (hlam : 0 < lam)
    {l m : ℕ} (hl : 0 < l) (hm : 0 < m) (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hEndpoint : ∀ e, endpointMass W lam l e ≤ T) {U : ℝ} (hU : 0 ≤ U) :
    let n := l + m
    let a := (l : ℝ) / (n : ℝ)
    let ha : a ∈ Ioo 0 1 := by
      have h : 0 < (n : ℝ) := by exact_mod_cast (by dsimp [n]; omega : 0 < n)
      exact ⟨div_pos (by exact_mod_cast hl) h, (div_lt_one h).mpr (by exact_mod_cast
        (by dsimp [n]; omega : l < n))⟩
    let b := standardizedEndpoint W lam n d
    let ρ := probeBlockScale W lam n
    let μ := scalarBridgeMeasure W hlam n d
    μ.real {x | 2 * (U / ρ) < dist (scaledProbePath W lam x)
      (completePrefix a b (brownianPrefixPath a ha.1.le ha.2.le (scaledProbePath W lam x)))} ≤
      T / endpointMass W lam n d *
        (probeProductMeasure W hlam m).real (chordDeviationEvent m (stepMean W lam) U) := by
  intro n a ha b ρ μ
  have hn : 0 < n := by dsimp [n]; omega
  letI : IsProbabilityMeasure μ := scalarBridgeMeasure_isProbability W hlam hn d
  let B := chordDeviationEvent m (stepMean W lam) U
  let A : Set (Fin n → ℕ) := {x | (fun i : Fin m =>
    reverseSteps x (Fin.castLE (Nat.le_add_left m l) i)) ∈ B}
  have hA : μ.real {x | 2 * (U / ρ) < dist (scaledProbePath W lam x)
      (completePrefix a b (brownianPrefixPath a ha.1.le ha.2.le (scaledProbePath W lam x)))} ≤ μ.real A := by
    apply ENNReal.toReal_mono (measure_ne_top μ A)
    apply measure_mono_ae
    filter_upwards [scalarBridgeMeasure_ae_fiber W hlam n d] with x hx hBad
    change (∑ i, x i) = d at hx
    by_contra! hGood
    have hTail := scaledProbePath_terminal_le W hlam hm x hGood
    rw [scaledProbePath_unitTimeOne, hx] at hTail
    have hρ : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact hBad.not_ge (dist_completePrefix_prefixPath_le ha _ (div_nonneg hU hρ) hTail)
  refine hA.trans ?_
  rw [scalarBridgeMeasure_real_apply]
  change scalarBridgeProbability W lam n d
    {x | reverseSteps x ∈ {y | (fun i : Fin m => y (Fin.castLE (Nat.le_add_left m l) i)) ∈ B}} ≤ _
  rw [scalarBridgeProbability_reverse]
  have heq : m + l = n := Nat.add_comm _ _
  exact scalarBridgeProbability_prefix_le_of_add_eq W hlam n m l d heq hn hT hEndpoint B

end

end SixVertexJams.Probe
