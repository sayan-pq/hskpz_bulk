import SixVertexJams.ArcticEdgeFreeBridgeReduction

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe Brownian LineEnsemble MeasureTheory
open scoped Topology

noncomputable section

private theorem eventually_uniform_bound_of_converging_tilts
    {S : Set ℝ} (hS : IsCompact S) (p : ℕ → ℝ → ℝ → ℝ) (ε : ℝ)
    (hMono : ∀ n u, Monotone (p n u))
    (hP : ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ (u : ℕ → ℝ) (v : ℝ),
      (∀ i, u i ∈ S) → v ∈ S → Tendsto u atTop (𝓝 v) →
      ∃ δ > 0, ∀ᶠ i in atTop, p (N i) (u i) δ ≤ ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ u ∈ S, p n u δ ≤ ε := by
  by_contra! hBad
  let e (j : ℕ) := 1 / (j + 1 : ℝ)
  have hPick (j : ℕ) : ∃ n ≥ j, ∃ u ∈ S, ε < p n u (e j) := by
    have hB := not_eventually.mp (hBad (e j) (by dsimp [e]; positivity))
    obtain ⟨n, hn, hN⟩ := frequently_atTop.mp hB j
    push_neg at hN
    exact ⟨n, hn, hN⟩
  choose n hn u hu hb using hPick
  have hN : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨v, hv, f, hf, hU⟩ := hS.tendsto_subseq hu
  have hfTop : Tendsto f atTop atTop := hf.tendsto_atTop
  obtain ⟨δ, hδ, hD⟩ := hP (n ∘ f) (hN.comp hfTop) (u ∘ f) v (fun i => hu (f i)) hv hU
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hfTop).eventually_lt_const hδ
  obtain ⟨i, hI, hE⟩ := (hD.and he).exists
  exact (not_lt_of_ge ((hMono (n (f i)) (u (f i)) hE.le).trans hI)) (hb (f i))

theorem exists_uniform_arcticModulus_bound (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (j T : ℕ) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hFree : StandardFreeBridgeLimit P j) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        windowRestriction (T : ℝ) (arcticEnsemble P σ u j) ∈ modulusBad δ ρ) ≤ ε := by
  apply eventually_uniform_bound_of_converging_tilts isCompact_Icc (fun n u δ =>
    probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
      windowRestriction (T : ℝ) (arcticEnsemble P σ u j) ∈ modulusBad δ ρ)) ε
  · intro n u a b hab
    apply probabilityOnConfigurations_mono
    rintro σ ⟨s, t, hs, ht⟩
    exact ⟨s, t, hs.trans_le hab, ht⟩
  · intro N hN u v hu hv hU
    exact exists_arcticModulus_bound_of_free P hN (fun i => hu₀.trans_le (hu i).1)
      (hu₀.trans_le hv.1) hU j T hε
      (arcticFreeMiddleBound_modulus_of_standardLimit P hFree (Fin.last j) (by positivity) hρ)

theorem exists_uniform_arcticGap_bound (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (j T : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hFree : StandardFreeBridgeLimit P (j + 1)) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁,
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        arcticEnsemble P σ u ∈ smallAdjacentGap j T δ) ≤ ε := by
  apply eventually_uniform_bound_of_converging_tilts isCompact_Icc (fun n u δ =>
    probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
      arcticEnsemble P σ u ∈ smallAdjacentGap j T δ)) ε
  · intro n u a b hab
    apply probabilityOnConfigurations_mono
    rintro σ ⟨t, ht, he⟩
    exact ⟨t, ht, he.trans_le hab⟩
  · intro N hN u v hu hv hU
    exact exists_arcticGap_bound_of_free P hN (fun i => hu₀.trans_le (hu i).1)
      (hu₀.trans_le hv.1) hU j T hε
      (arcticFreeMiddleBound_gap_of_standardLimit P hFree (Fin.castSucc_lt_succ (i := Fin.last j))
        (Nat.cast_nonneg T) (by linarith))

/-- Compact positive tilt sequences satisfy the tightness assertion of
Proposition 6.5 under the free lattice bridge convergence. -/
theorem isTight_arcticEnsembleLaw_compact_tilts_of_free (P : Parameters)
    {u₀ u₁ : ℝ} (hu₀ : 0 < u₀) (hRange : u₀ ≤ u₁)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Icc u₀ u₁)
    (hFree : ∀ m : ℕ, StandardFreeBridgeLimit P m) :
    IsTightMeasureSet (range fun i => (arcticEnsembleLaw P (N i) (u i) : Measure Ensemble)) := by
  apply isTight_arcticEnsembleLaw_of_height_modulus P hN (Eventually.of_forall hu)
    (arcticRankHeightTight P hu₀ hRange)
  intro j T ε ρ hε hρ
  obtain ⟨δ, hδ, hB⟩ := exists_uniform_arcticModulus_bound P (u₁ := u₁) hu₀ j T hρ hε (hFree j)
  exact ⟨δ, hδ, (hN.eventually hB).mono fun i hi => hi (u i) (hu i)⟩

/-- The ordered Brownian Gibbs limit assertion holds along all compact
positive tilt sequences under the free lattice bridge convergence. -/
theorem arcticEnsembleLimit_ordered_Gibbs_compact_tilts_of_free (P : Parameters)
    {u₀ u₁ : ℝ} (hu₀ : 0 < u₀)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Icc u₀ u₁)
    (hFree : ∀ m : ℕ, StandardFreeBridgeLimit P m)
    {μ : ProbabilityMeasure Ensemble} (hμ : Tendsto (fun i => arcticEnsembleLaw P (N i) (u i)) atTop (𝓝 μ)) :
    (∀ᵐ L ∂(μ : Measure Ensemble), StrictlyOrdered L) ∧ HasBrownianGibbs 2 (μ : Measure Ensemble) := by
  obtain ⟨v, hv, f, hf, hU⟩ := isCompact_Icc.tendsto_subseq hu
  exact arcticEnsembleLimit_ordered_Gibbs_of_standardFreeBridgeLimit P (hN.comp hf.tendsto_atTop)
    (fun i => hu₀.trans_le (hu (f i)).1) (hu₀.trans_le hv.1) hU hFree (hμ.comp hf.tendsto_atTop)

end

end SixVertexJams.WindowLowerTail
