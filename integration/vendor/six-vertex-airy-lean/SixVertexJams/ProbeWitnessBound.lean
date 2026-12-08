import SixVertexJams.NegativeProbeMoment
import SixVertexJams.ProbeDrift
import SixVertexJams.WitnessLocalization

/-!
# From the anchored probe to a window witness
-/

namespace SixVertexJams.WindowLowerTail

open MeasureTheory Set Probe Spectral
open scoped BigOperators

noncomputable section

theorem probeScaledHeight_eq_witness (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    {u : ℝ} (hu : 0 < u) (Q : ℝ) (j : Fin (n + 1)) :
    probeScaledHeight P u Q σ j = witnessScaledHeight P σ (curveHeightAtTilt P u) Q j := by
  rw [probeScaledHeight, witnessScaledHeight, discreteArcticTangent_eq_graph P n hu, graphTangentOnLattice]
  push_cast
  rfl

set_option maxHeartbeats 450000 in
/-- Bound failure of the actual one-based witness window by the three bad
events on the configuration and the independent tilted walk. -/
theorem arcticWitnessFailure_le_probe_bad_events (P : Parameters) {n : ℕ}
    {u k M b L : ℝ} (hu : 0 < u) (huk : 0 < u + k) (hM : 1 ≤ M) (hb : 0 < b)
    (hL : L ^ 2 ≤ b / 32) (hSmall : b / 2 ≤ M / 64) (anchor : Fin (n + 1))
    (ha₀ : 0 ≤ (n + 1 : ℝ) * curveHeightAtTilt P u - anchor.val)
    (ha₁ : (n + 1 : ℝ) * curveHeightAtTilt P u - anchor.val ≤ 1)
    (hSlope : stepMean P.weights u ≤ M * (n + 1 : ℝ) ^ (1 / 3 : ℝ) / 4)
    (hTilt : |stepMean P.weights (u + k) - stepMean P.weights u| ≤
      L * Real.sqrt M / (n + 1 : ℝ) ^ (1 / 3 : ℝ)) :
    let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
    let μ := Configuration.probabilityMeasure P.weights (n + 1)
    let ν := inhomogeneousProbeMeasure P.weights (anchorRowTilt anchor u k) (anchorRowTilt_pos anchor hu huk)
    let X := finiteCenteredSteps P.weights (anchorRowTilt anchor u k) (fun i (ω : Fin (n + 1) → ℕ) => ω i)
    probabilityOnConfigurations P.weights
      (arcticWitnessFailure P (N := n + 1) (curveHeightAtTilt P u) (1 + 1 / Real.sqrt b) M Q) ≤
      μ.real {σ | M / 64 < arcticEnvelopeHeight P u b σ} +
      ν.real (anchoredDeviationEvent X (n + 1) anchor.val (b / 8) Q (M / 64)) +
      (anchoredProbeJointLaw P hu huk anchor).real {z | fullProbeScaledPeak P u Q anchor z < -(M / 8)} := by
  intro Q μ ν X
  let y := curveHeightAtTilt P u
  have hQ : 1 ≤ Q := by
    dsimp only [Q]
    exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  let A : Set (Configuration (n + 1)) := {σ | M / 64 < arcticEnvelopeHeight P u b σ}
  let B : Set (Fin (n + 1) → ℕ) := anchoredDeviationEvent X (n + 1) anchor.val (b / 8) Q (M / 64)
  let C : Set (Configuration (n + 1) × (Fin (n + 1) → ℕ)) :=
    {z | fullProbeScaledPeak P u Q anchor z < -(M / 8)}
  let E : Set (Configuration (n + 1)) := {σ | arcticWitnessFailure P y (1 + 1 / Real.sqrt b) M Q σ}
  have hSub : E ×ˢ (univ : Set (Fin (n + 1) → ℕ)) ⊆ (A ×ˢ univ ∪ univ ×ˢ B) ∪ C := by
    rintro ⟨σ, x⟩ ⟨hE, _⟩
    by_cases hA : σ ∈ A
    · exact Or.inl (Or.inl ⟨hA, mem_univ _⟩)
    by_cases hB : x ∈ B
    · exact Or.inl (Or.inr ⟨mem_univ _, hB⟩)
    by_cases hC : (σ, x) ∈ C
    · exact Or.inr hC
    exfalso
    have hV : arcticEnvelopeHeight P u b σ ≤ M / 64 := le_of_not_gt hA
    have hcm : -(M / 8) ≤ fullProbeScaledPeak P u Q anchor (σ, x) := le_of_not_gt hC
    have hS := (hasDerivAt_arcticGraph P (curveHeightAtTilt_mem_range P hu)).deriv
    rw [curveTiltAtHeight_curveHeightAtTilt P hu] at hS
    apply (not_arcticWitnessFailure_of_bounds P σ hM hQ hb (hS ▸ hSlope)
      (probeScaledIncrement P.weights u Q anchor x) _ _ _) hE
    · intro j
      have h := witnessScaledHeight_le_of_arcticEnvelope P hu σ b j
      linarith only [h, hV]
    · intro j
      simpa only [witnessScaledTime, Nat.cast_add, Nat.cast_one, y] using
        probeScaledIncrement_lower_of_envelope P.weights hQ (zero_le_one.trans hM) hb hL hSmall anchor
          ha₀ ha₁ hTilt x hB j
    · rw [fullProbeScaledPeak, probeScaledMaximum_eq_sup P u (zero_lt_one.trans_le hQ)] at hcm
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (n + 1) =>
        probeScaledHeight P u Q σ j - probeScaledIncrement P.weights u Q anchor x j)
      rw [hj, probeScaledHeight_eq_witness P σ hu Q] at hcm
      exact ⟨j, by simpa only [neg_div] using hcm⟩
  letI : IsProbabilityMeasure μ := Configuration.probabilityMeasure_isProbability P.weights (n + 1)
  letI : IsProbabilityMeasure ν := inhomogeneousProbeMeasure_isProbability P.weights _ _
  have hμone : μ.real univ = 1 := by simp [measureReal_def]
  have hνone : ν.real univ = 1 := by simp [measureReal_def]
  have hE : μ.real E = probabilityOnConfigurations P.weights
      (arcticWitnessFailure P (N := n + 1) y (1 + 1 / Real.sqrt b) M Q) := by
    classical
    rw [probabilityOnConfigurations_eq_sum]
    exact Configuration.probabilityMeasure_real_eq_sum P.weights E
  change probabilityOnConfigurations P.weights (arcticWitnessFailure P (N := n + 1) y (1 + 1 / Real.sqrt b) M Q) ≤
    μ.real A + ν.real B + (μ.prod ν).real C
  rw [← hE, ← show (μ.prod ν).real (E ×ˢ univ) = μ.real E by
    rw [measureReal_prod_prod, hνone, mul_one]]
  apply (measureReal_mono hSub).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add_right
  apply (measureReal_union_le _ _).trans_eq
  rw [measureReal_prod_prod, measureReal_prod_prod, hνone, hμone, mul_one, one_mul]

set_option maxHeartbeats 650000 in
/-- Proposition 5.4 in the moderate range, for a compact tilt interval. -/
theorem exists_arcticWitnessFailure_moderate (P : Parameters) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ A M₀ C c : ℝ, 1 ≤ A ∧ 1 ≤ M₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (u M : ℝ), u ∈ Icc a b → M₀ ≤ M → M ≤ ((n + 1 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 →
        probabilityOnConfigurations P.weights (arcticWitnessFailure P (N := n + 1)
          (curveHeightAtTilt P u) A M ((n + 1 : ℝ) ^ (1 / 3 : ℝ))) ≤ C * Real.exp (-c * (M * Real.sqrt M)) := by
  obtain ⟨κ, C₁, c₁, hκ, hC₁, hc₁, hEnvelope⟩ := arcticEnvelopeHeight_tail P ha hab
  let J := Icc (a / 2) b
  have hJ : J ⊆ Ioi (0 : ℝ) := fun _ h => (half_pos ha).trans_le h.1
  obtain ⟨C₂, hC₂, c₂, hc₂, hWalk⟩ := exists_anchoredDeviation_tail P.weights
    (show IsCompact J from isCompact_Icc) hJ (show 0 < κ / 8 by positivity)
  obtain ⟨δ, C₃, hδ, hC₃, hMoment⟩ := exists_anchoredProbeJointMoment_bound (b := b) P ha
  obtain ⟨D, hD, hLip⟩ := exists_stepMean_compact_lipschitz P.weights (b := b) (half_pos ha)
  let B := Real.sqrt (κ / 32)
  have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
  let ρ := min (min δ (a / 2)) (B / (D + 1))
  have hρ : 0 < ρ := lt_min (lt_min hδ (half_pos ha)) (div_pos hB (by positivity))
  have hρδ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρa : ρ ≤ a / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρD : (D * ρ) ^ 2 ≤ κ / 32 := by
    have h := (le_div_iff₀ (by positivity : 0 < D + 1)).mp
      (show ρ ≤ B / (D + 1) from min_le_right _ _)
    have h' : D * ρ ≤ B := by linarith only [h, hρ]
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ D * ρ) hB.le).mpr h'
    simpa only [B, Real.sq_sqrt (show 0 ≤ κ / 32 by positivity)] using hs
  let β := stepMean P.weights a
  have hβ : 0 < β := rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2) ha
  let A := 1 + 1 / Real.sqrt κ
  let M₀ := max 1 (max (4 * β) (32 * κ))
  let C := C₁ + C₂ + C₃
  let c := min (min (c₁ / 512) (c₂ / 512)) (ρ / 8)
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hC : 0 < C := by dsimp only [C]; positivity
  have hc : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨A, M₀, C, c, hA, hM₀, hC, hc, ?_⟩
  intro n u M hu hM₁ hMQ
  let N : ℝ := n + 1
  let Q := N ^ (1 / 3 : ℝ)
  let y := curveHeightAtTilt P u
  have hN : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hQ : 1 ≤ Q := Real.one_le_rpow hN (by norm_num)
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hM : 1 ≤ M := hM₀.trans hM₁
  have hM' : 0 ≤ M := zero_le_one.trans hM
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hu₀ : 0 < u := ha.trans_le hu.1
  let k := -(ρ * Real.sqrt M / Q)
  have hk : k < 0 := neg_neg_of_pos (div_pos (mul_pos hρ (Real.sqrt_pos.mpr hMpos)) hQp)
  have hkabs : |k| = ρ * Real.sqrt M / Q := by rw [abs_of_neg hk]; simp [k]
  have hsqrt : Real.sqrt M ≤ Q := (Real.sqrt_le_iff.mpr ⟨hQp.le, hMQ⟩)
  have hkρ : |k| ≤ ρ := by
    rw [hkabs]
    exact (div_le_iff₀ hQp).mpr (mul_le_mul_of_nonneg_left hsqrt hρ.le)
  have hku : u + k ∈ J := by
    have ha' := (abs_le.mp (hkρ.trans hρa)).1
    exact ⟨by linarith only [ha', hu.1], by linarith only [hk, hu.2]⟩
  have hku₀ : 0 < u + k := hJ hku
  have huJ : u ∈ J := ⟨(half_le_self ha.le).trans hu.1, hu.2⟩
  have hTilt : |stepMean P.weights (u + k) - stepMean P.weights u| ≤ D * ρ * Real.sqrt M / Q := by
    have h := hLip (u + k) u hku huJ
    rwa [add_sub_cancel_left, hkabs, ← mul_div_assoc, ← mul_assoc] at h
  let m := N * y
  obtain ⟨hy₀, hy₁, hy₂⟩ := curveAtTilt_ranges P hu₀
  have hm₀ : 0 ≤ m := mul_nonneg (zero_le_one.trans hN) hy₀.le
  have hm₁ : m < N := mul_lt_of_lt_one_right (zero_lt_one.trans_le hN) (hy₁.trans hy₂)
  let anchor : Fin (n + 1) := ⟨⌊m⌋₊, (Nat.floor_lt hm₀).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using hm₁)⟩
  have ha₀ : 0 ≤ m - anchor.val := sub_nonneg.mpr (Nat.floor_le hm₀)
  have ha₁ : m - anchor.val ≤ 1 := by
    have h : m < (anchor.val : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h]
  have hS₀ : 4 * β ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM₁
  have hS₁ : 32 * κ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM₁
  have hV : stepMean P.weights u ≤ β :=
    (rowSlope_strictAntiOn (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2)).antitoneOn ha hu₀ hu.1
  have hSl : stepMean P.weights u ≤ M * Q / 4 := by
    nlinarith only [hV, hS₀, mul_nonneg hM' (sub_nonneg.mpr hQ)]
  have hBad := arcticWitnessFailure_le_probe_bad_events P hu₀ hku₀ hM hκ hρD
    (by linarith only [hS₁]) anchor ha₀ ha₁ hSl hTilt
  let O := M * Real.sqrt M
  have hO : 0 ≤ O := by dsimp only [O]; positivity
  have hPow : (M / 64) * Real.sqrt (M / 64) = O / 512 := by
    dsimp only [O]
    rw [Real.sqrt_div hM', show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]]
    ring
  have hPow' : (M / 64) ^ (3 / 2 : ℝ) = O / 512 := by
    have h := pow_sqrt (by positivity : 0 ≤ M / 64) 3
    norm_num only [Nat.cast_ofNat] at h
    rw [← h]
    rw [pow_succ, Real.sq_sqrt (by positivity : 0 ≤ M / 64), hPow]
  have hTop := hEnvelope n u (M / 64) hu (by positivity)
  rw [hPow'] at hTop
  let θ := anchorRowTilt anchor u k
  let hθ (j : Fin (n + 1)) : θ j ∈ J := by
    dsimp only [θ, anchorRowTilt]
    split_ifs
    · exact hku
    · exact huJ
  let ν := inhomogeneousProbeMeasure P.weights θ (anchorRowTilt_pos anchor hu₀ hku₀)
  let E := anchoredDeviationEvent
    (finiteCenteredSteps P.weights θ (fun j (ω : Fin (n + 1) → ℕ) => ω j)) (n + 1) anchor.val (κ / 8) Q (M / 64)
  have hWalk' := hWalk θ hθ (fun j (ω : Fin (n + 1) → ℕ) => ω j)
    (fun _ => measurable_of_countable _) (inhomogeneousProbeMeasure_independent P.weights θ _)
    (inhomogeneousProbeMeasure_evaluation P.weights θ _) anchor.val anchor.isLt.le hQ
    (show 0 ≤ M / 64 by positivity)
  change ν.real E ≤ C₂ * Real.exp (-c₂ * min ((M / 64) * Real.sqrt (M / 64)) (M / 64 * Q)) at hWalk'
  have hMin : min ((M / 64) * Real.sqrt (M / 64)) (M / 64 * Q) = (M / 64) * Real.sqrt (M / 64) :=
    min_eq_left (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (by linarith only [hM'])).trans hsqrt) (by positivity))
  rw [hMin, hPow] at hWalk'
  have hm := hMoment n u k Q hu (by rw [abs_of_neg hk] at hkρ; linarith only [hkρ, hρδ])
    hk hQp hu₀ hku₀ anchor ha₀ ha₁
  have hPeak := measureReal_probePeak_lt_of_moment (fullProbeScaledPeak P u Q anchor)
    (measurable_of_countable _) hk.le hQp.le hC₃.le hm (d := M / 8)
  have hExp : k * Q * (M / 8) = -(ρ / 8) * O := by
    dsimp only [k, O]
    field_simp
  rw [hExp] at hPeak
  have hF : (Configuration.probabilityMeasure P.weights (n + 1)).real
      {σ | M / 64 < arcticEnvelopeHeight P u κ σ} =
      configurationEventMass P.weights {σ : Configuration (n + 1) | M / 64 < arcticEnvelopeHeight P u κ σ} := by
    classical
    rw [configurationEventMass, Configuration.probabilityMeasure_real_eq_sum]
  dsimp only at hBad
  rw [hF] at hBad
  refine hBad.trans ?_
  have hDecay (p r : ℝ) (hp : 0 ≤ p) (hr : c ≤ r) :
      p * Real.exp (-r * O) ≤ p * Real.exp (-c * O) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hr) hO)) hp
  rw [show -c₁ * (O / 512) = -(c₁ / 512) * O by ring] at hTop
  rw [show -c₂ * (O / 512) = -(c₂ / 512) * O by ring] at hWalk'
  have h₁ := hTop.trans (hDecay C₁ _ hC₁.le ((min_le_left _ _).trans (min_le_left _ _)))
  have h₂ := hWalk'.trans (hDecay C₂ _ hC₂.le ((min_le_left _ _).trans (min_le_right _ _)))
  have h₃ := hPeak.trans (hDecay C₃ _ hC₃.le (min_le_right _ _))
  dsimp only [C]
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add h₁ h₂) h₃

/-- Proposition 5.4 at heights in any compact subset of the arctic graph. -/
theorem exists_arcticWitnessFailure_tail (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange P) :
    ∃ A C c : ℝ, 1 ≤ A ∧ 0 < C ∧ 0 < c ∧
      ∀ (N : ℕ) (y M Q : ℝ), 0 < N → y ∈ I → 1 ≤ Q → Q ^ 3 = N → 1 ≤ M →
        probabilityOnConfigurations P.weights (arcticWitnessFailure P (N := N) y A M Q) ≤
          C * Real.exp (-c * (M * Real.sqrt M)) := by
  by_cases he : I.Nonempty
  · have hMono := (rowSlope_strictAntiOn (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2)).antitoneOn
    have hY := (continuousOn_curveTiltAtHeight P).mono hSub
    obtain ⟨yl, hyl, hMin⟩ := hI.exists_isMinOn he hY
    obtain ⟨yr, hyr, hMax⟩ := hI.exists_isMaxOn he hY
    let a := curveTiltAtHeight P yl
    let b := curveTiltAtHeight P yr
    have ha : 0 < a := curveTiltAtHeight_pos P (hSub hyl)
    have hab : a ≤ b := hMin hyr
    obtain ⟨A, M₀, C, c, hA, hM₀, hC, hc, hMiddle⟩ := exists_arcticWitnessFailure_moderate P ha hab
    let β := stepMean P.weights a
    have hβ : 0 ≤ β := (rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) 2) ha).le
    have hS (y : ℝ) (hy : y ∈ I) : deriv (arcticGraph P) y ≤ β := by
      rw [(hasDerivAt_arcticGraph P (hSub hy)).deriv]
      exact hMono ha (curveTiltAtHeight_pos P (hSub hy)) (hMin hy)
    obtain ⟨C', hC', c', hc', hTail⟩ := exists_arcticWitnessFailure_tail_of_middle P I
      hSub hS hA hβ hM₀ zero_lt_one hC hc (by
        intro N y M Q hN hy hQ hCube hMinM hMaxM
        cases N with
        | zero => omega
        | succ n =>
          let u := curveTiltAtHeight P y
          have hu : u ∈ Icc a b := ⟨hMin hy, hMax hy⟩
          have hy' : curveHeightAtTilt P u = y := curveHeightAtTilt_curveTiltAtHeight P (hSub hy)
          have hQEq : Q = (n + 1 : ℝ) ^ (1 / 3 : ℝ) := by
            have h := congrArg (fun x : ℝ => x ^ (1 / 3 : ℝ)) hCube
            change (Q ^ 3) ^ (1 / 3 : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) at h
            rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
              Real.pow_rpow_inv_natCast (zero_le_one.trans hQ) (by decide : 3 ≠ 0)] at h
            simpa [Nat.cast_succ, one_div] using h
          have hMq : M ≤ ((n + 1 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by rw [← hQEq]; rwa [one_mul] at hMaxM
          have h := hMiddle n u M hu hMinM hMq
          rwa [hy', ← hQEq] at h)
    exact ⟨A, C', c', hA, hC', hc', hTail⟩
  · exact ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun _ y _ _ _ hy => (he ⟨y, hy⟩).elim⟩

end

end SixVertexJams.WindowLowerTail
