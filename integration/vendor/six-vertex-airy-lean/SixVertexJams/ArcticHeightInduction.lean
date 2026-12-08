import SixVertexJams.ArcticRankCompactHeight

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe
open scoped Topology

noncomputable section

theorem arcticEnsemble_le_top (P : Parameters) {n : ℕ} (σ : Configuration (n + 1)) (j : ℕ)
    {u t : ℝ} (hu : 0 < u) (hRow : 0 ≤ arcticRowTime P n u t) (hN : arcticRowTime P n u t < n + 1)
    (hPresent : j < ⌊arcticRowTime P n u t⌋₊) :
    arcticEnsemble P σ u j t ≤ arcticEnsemble P σ u 0 t := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hGap := arcticEnsemble_gap P σ j hu hRow hPresent hN
      have hQ := inv_nonneg.mpr (probeVerticalScale_pos P n hu).le
      exact ((le_add_of_nonneg_right hQ).trans hGap).trans (ih (by omega))

/-- Uniform compact height tightness of one rank. -/
def ArcticRankHeightTight (P : Parameters) (u₀ u₁ : ℝ) (j : ℕ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∃ M > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
    probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
      ∃ t : ℝ, |t| ≤ T ∧ M < |arcticEnsemble P σ u j t|) < ε

/-- Uniform high-probability occurrence of witnesses on both sides of a compact interval. -/
def ArcticRankHasWitnesses (P : Parameters) (u₀ u₁ : ℝ) (j : ℕ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∃ A > T + 1, ∃ B ≥ A, ∃ K > 0,
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      probabilityOnConfigurations P.weights (arcticRankWitnessFailure (n := n) P u j A B K) < ε

theorem arcticRankWitnessFailure_mono_height (P : Parameters) {n j : ℕ} {u A B K K' : ℝ}
    (h : K ≤ K') (σ : Configuration (n + 1))
    (hBad : arcticRankWitnessFailure P u j A B K' σ) :
    arcticRankWitnessFailure P u j A B K σ := by
  exact hBad.imp (fun h' r hr => (h' r hr).trans_le (neg_le_neg h))
    (fun h' r hr => (h' r hr).trans_le (neg_le_neg h))

set_option maxHeartbeats 850000 in
theorem arcticRankHeightTight_succ_of_witnesses (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (j : ℕ)
    (hPrev : ArcticRankHeightTight P u₀ u₁ j)
    (hWitness : ArcticRankHasWitnesses P u₀ u₁ (j + 1)) :
    ArcticRankHeightTight P u₀ u₁ (j + 1) := by
  intro T hT ε hε
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A, hA, B, hB, K₁, hK₁, hW⟩ := hWitness T hT η hη
  have hB₀ : 0 ≤ B := by linarith only [hT, hA, hB]
  obtain ⟨K₂, hK₂, hP⟩ := hPrev B hB₀ η hη
  obtain ⟨K₃, hK₃, hTop⟩ := arcticEnsemble_top_compact_height_tight P hu₀ hU hT hη
  obtain ⟨C, hC, c, hc, e, he, hTail⟩ := exists_arcticRank_compact_lower_bound P hu₀ hU hT hA hB (j + 1)
  let K := max K₁ K₂
  have hK : 0 < K := hK₁.trans_le (le_max_left _ _)
  have hExp : Tendsto (fun D : ℝ => C * Real.exp (-(c * e) * D)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c * e) (mul_pos hc he)
    simpa only [Real.rpow_zero, one_mul, mul_zero] using tendsto_const_nhds.mul h
  obtain ⟨D, hD, hExpD⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hExp.eventually_lt_const hη)).exists
  have hD₀ := zero_le_one.trans hD
  have hExpD' : C * Real.exp (-c * min (e * D ^ 2) (e * D)) < η := by
    have hSq : D ≤ D ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hD hD₀]
    rw [min_eq_right (mul_le_mul_of_nonneg_left hSq he.le), show -c * (e * D) = -(c * e) * D by ring]
    exact hExpD
  let M := max K₃ (K + D)
  have hM : 0 < M := hK₃.trans_le (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hW, hP, hTop, hTail, eventually_arcticRowTime_in_rank_range P hu₀ hU hT (j + 1)]
    with n hWn hPn hTopn hTailn hRows
  intro u hu
  let lower := arcticRankLowerFailure (n := n) P u (j + 1) T (K + D)
  let topBad (σ : Configuration (n + 1)) := ∃ t : ℝ, |t| ≤ T ∧ K₃ < |arcticEnsemble P σ u 0 t|
  have hContain (σ : Configuration (n + 1))
      (h : ∃ t : ℝ, |t| ≤ T ∧ M < |arcticEnsemble P σ u (j + 1) t|) :
      lower σ ∨ topBad σ := by
    obtain ⟨t, ht, hBad⟩ := h
    obtain ⟨hr, hPresent, hN⟩ := hRows u hu t ht
    rcases lt_or_ge (arcticEnsemble P σ u (j + 1) t) (-M) with hLow | hHi
    · exact Or.inl ⟨t, ht, hLow.trans_le (neg_le_neg (le_max_right _ _))⟩
    · right
      refine ⟨t, ht, ?_⟩
      have hPositive : M < arcticEnsemble P σ u (j + 1) t :=
        (lt_abs.mp hBad).resolve_right (by linarith only [hHi])
      exact (lt_of_le_of_lt (le_max_left _ _) hPositive).trans_le
        ((arcticEnsemble_le_top P σ (j + 1) (hu₀.trans_le hu.1) hr hN (by omega)).trans (le_abs_self _))
  have hMain := (probabilityOnConfigurations_mono P.weights hContain).trans
    (probabilityOnConfigurations_or_le P.weights lower topBad)
  have hWn' := (probabilityOnConfigurations_mono P.weights
    (arcticRankWitnessFailure_mono_height P (le_max_left K₁ K₂))).trans_lt (hWn u hu)
  have hPn' : probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        0 < j + 1 ∧ arcticRankLowerFailure P u (j + 1 - 1) B K σ) < η := by
    apply lt_of_le_of_lt (probabilityOnConfigurations_mono P.weights ?_) (hPn u hu)
    intro σ h
    obtain ⟨t, ht, hBad⟩ := h.2
    refine ⟨t, ht, ?_⟩
    rw [Nat.add_sub_cancel] at hBad
    have hTight : arcticEnsemble P σ u j t < -K₂ := hBad.trans_le (neg_le_neg (le_max_right _ _))
    exact (lt_neg.mp hTight).trans_le (neg_le_abs _)
  have hLocal := hTailn u hu K D hD₀
  have hTop' := hTopn u hu
  have hSum : probabilityOnConfigurations P.weights lower + probabilityOnConfigurations P.weights topBad < ε := by
    change probabilityOnConfigurations P.weights lower ≤ _ at hLocal
    change probabilityOnConfigurations P.weights topBad < η at hTop'
    dsimp only [η] at hWn' hPn' hExpD' hTop'
    linarith only [hLocal, hWn', hPn', hExpD', hTop']
  exact hMain.trans_lt hSum

theorem arcticRankHeightTight_of_witnesses (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (j : ℕ)
    (hWitness : ∀ k < j, ArcticRankHasWitnesses P u₀ u₁ (k + 1)) :
    ArcticRankHeightTight P u₀ u₁ j := by
  induction j with
  | zero =>
      intro T hT ε hε
      exact arcticEnsemble_top_compact_height_tight P hu₀ hU hT hε
  | succ j ih =>
      exact arcticRankHeightTight_succ_of_witnesses P hu₀ hU j
        (ih (fun k hk => hWitness k (hk.trans (Nat.lt_succ_self j))))
        (hWitness j (Nat.lt_succ_self j))

end

end SixVertexJams.WindowLowerTail
