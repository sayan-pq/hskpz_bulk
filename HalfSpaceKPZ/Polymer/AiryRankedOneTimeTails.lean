module

public import HalfSpaceKPZ.Polymer.HermiteEdgeCountTrace
public import HalfSpaceKPZ.Polymer.AiryRankedProcess
public import HalfSpaceKPZ.Polymer.AiryNegativeDiagonalBounds
public import HalfSpaceKPZ.Polymer.NoncollidingOUPathMarkov

/-! # One-time rank tails from tilted Hermite counts -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem measureReal_event_mul_le_integral_pow_count {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} (mS : MeasurableSet S)
    (A : Ω → ℕ) (mA : Measurable A) (M i : ℕ) (hA : ∀ ω, A ω ≤ M)
    (z : ℝ) (hz : 0 ≤ z) (hS : ∀ ω ∈ S, z^i ≤ z^(A ω)) :
    μ.real S*z^i ≤ ∫ ω, z^(A ω) ∂μ := by
  have hPoint (ω : Ω) : S.indicator (fun _ ↦ z^i) ω ≤ z^(A ω) := by
    by_cases h : ω ∈ S
    · rw [indicator_of_mem h]
      exact hS ω h
    · rw [indicator_of_notMem h]
      exact pow_nonneg hz _
  have mB : Measurable (fun ω ↦ z^(A ω)) := (measurable_of_countable (fun j : ℕ ↦ z^j)).comp mA
  have hB : Integrable (fun ω ↦ z^(A ω)) μ := by
    refine (integrable_const ((max 1 z)^M)).mono' mB.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hz _)]
    exact (pow_le_pow_left₀ hz (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (hA ω))
  have h := integral_mono ((integrable_const (z^i)).indicator mS) hB hPoint
  rwa [integral_indicator mS,integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at h

private theorem finiteHermiteRankTail_le_pgf (n rank : ℕ) (hr : rank < n+1) (s b z w : ℝ)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hw : 1 ≤ w) :
    let T (_ : Fin 1) := s
    let ht : StrictMono T := fun a h hh ↦ (hh.ne (Subsingleton.elim a h)).elim
    let ρ := hermiteSoftEdgeRankedLaw n T ht id (fun _ : Fin 1 ↦ rank)
    let E := Iic (fun _ : Fin 1 ↦ b)
    let b₀ := hermiteSoftEdgePosition (n+1) b
    let ν := noncollidingOUStationaryLaw (n+1)
    ((ρ : Measure _).real E)*z^rank ≤ (∫ x, z^(configurationAboveCount x b₀) ∂ν) ∧
    ((ρ : Measure _).real Eᶜ)*w^(rank+1) ≤ (∫ x, w^(configurationAboveCount x b₀) ∂ν) := by
  intro T ht ρ E b₀ ν
  let q := hermiteSoftEdgeCorrelations n T ht
  let μ := noncollidingOUChain (n+1) q
  let V (x : Fin (n+1) → ℝ) := configurationAboveCount x b₀
  let map0 (ω : ℕ → Fin (n+1) → ℝ) := ω 0
  let C : Set (Fin (n+1) → ℝ) := {x | V x ≤ rank}
  have mV : Measurable V := measurable_configurationAboveCount _
  have mC : MeasurableSet C := mV measurableSet_Iic
  have mE : MeasurableSet E := measurableSet_realPi_Iic _
  have m0 : Measurable map0 := measurable_pi_apply _
  have hν : μ.map map0 = ν := noncollidingOUChain_map_eval (n+1) q 0
  have i₀ : ∀ x : Fin (n+1) → ℝ, V x ≤ n+1 := by
    intro x
    unfold V configurationAboveCount
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have hδ : 0 < hermiteSoftEdgeSpatialMesh (n+1) := by unfold hermiteSoftEdgeSpatialMesh; positivity
  let W := hermiteSoftEdgeRankedObservation n (id : Fin 1 → Fin 1) (fun _ : Fin 1 ↦ rank)
  have hEvent : W ⁻¹' E = map0 ⁻¹' C := by
    ext ω
    change (∀ j : Fin 1, hermiteSoftEdgeRankedObservation n (id : Fin 1 → Fin 1)
      (fun _ : Fin 1 ↦ rank) ω j ≤ b) ↔ V (ω 0) ≤ rank
    simp only [Fin.forall_fin_one,hermiteSoftEdgeRankedObservation,dite_eq_left hr,id_eq,
      orderedConfiguration_le_iff_count]
    have hCount :
        configurationAboveCount (hermiteSoftEdgeConfiguration n ω (0 : Fin 1)) b = V (ω 0) := by
      unfold configurationAboveCount V
      congr 1
      ext j
      rw [Finset.mem_filter,Finset.mem_filter]
      simp only [Finset.mem_univ,true_and]
      change b < (hermiteSoftEdgeSpatialMesh (n+1))⁻¹*(ω 0 j-2*√((n+1:ℕ):ℝ)) ↔ b₀ < ω 0 j
      rw [lt_inv_mul_iff₀ hδ]
      unfold b₀ hermiteSoftEdgePosition
      constructor <;> intro h <;> linarith only [h]
    rw [hCount]
  have hProb : (ρ : Measure _).real E = ν.real C := by
    rw [hermiteSoftEdgeRankedLaw_real _ _ _ _ _ mE,hEvent,← hν]
    unfold Measure.real
    rw [Measure.map_apply m0 mC]
  have hCompl : (ρ : Measure _).real Eᶜ = ν.real Cᶜ := by
    rw [measureReal_compl mE,measureReal_compl mC,probReal_univ,probReal_univ,hProb]
  rw [hProb,hCompl]
  have hL := measureReal_event_mul_le_integral_pow_count ν mC V mV (n+1) rank i₀ z
    hz₀ (fun x hx ↦ by
      have hx' : V x ≤ rank := hx
      rw [show rank = V x+(rank-V x) by omega,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hz₀ _) (pow_le_one₀ hz₀ hz₁))
  have hU := measureReal_event_mul_le_integral_pow_count ν mC.compl V mV (n+1) (rank+1) i₀ w
    (zero_le_one.trans hw) (fun x hx ↦ by
      have hx' : ¬V x ≤ rank := hx
      exact pow_le_pow_right₀ hw (by omega))
  exact ⟨hL,hU⟩

/-- Upper bounds for the finite stationary count generating functions
give the corresponding tilted bounds for the one-time Airy ranks. -/
theorem airyRankedProcessLaw_oneTime_tilt_tail_of_stationary_bounds (rank : ℕ) (s b z w : ℝ)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hw : 1 ≤ w)
    (L U : ℕ → ℝ) (l u : ℝ) (hL : Tendsto L atTop (𝓝 l)) (hU : Tendsto U atTop (𝓝 u))
    (hLower : ∀ᶠ n in atTop, (∫ x, z^(configurationAboveCount x (hermiteSoftEdgePosition (n+1) b))
      ∂noncollidingOUStationaryLaw (n+1)) ≤ L n)
    (hUpper : ∀ᶠ n in atTop, (∫ x, w^(configurationAboveCount x (hermiteSoftEdgePosition (n+1) b))
      ∂noncollidingOUStationaryLaw (n+1)) ≤ U n) :
    (airyRankedProcessLaw.real {x | x (rank,s) ≤ b})*z^rank ≤ l ∧
    (airyRankedProcessLaw.real {x | b < x (rank,s)})*w^(rank+1) ≤ u := by
  let T (_ : Fin 1) := s
  have ht : StrictMono T := fun a h hh ↦ (hh.ne (Subsingleton.elim a h)).elim
  let ρ := airyRankedFiniteLaw T ht id (fun _ : Fin 1 ↦ rank)
  let ρn (n : ℕ) := hermiteSoftEdgeRankedLaw n T ht id (fun _ : Fin 1 ↦ rank)
  let E : Set (Fin 1 → ℝ) := Iic (fun _ ↦ b)
  let F (x : ℕ × ℝ → ℝ) (_ : Fin 1) := x (rank,s)
  have mF : Measurable F := Measurable.of_eval (fun _ ↦ measurable_pi_apply _)
  have hF : airyRankedProcessLaw.map F = (ρ : Measure _) := airyRankedProcessLaw_map_eval T ht id _
  have mE : MeasurableSet E := measurableSet_realPi_Iic _
  have hEvt : F ⁻¹' E = {x | x (rank,s) ≤ b} := by
    ext x
    simp [F,E,Pi.le_def]
  have hComp : F ⁻¹' Eᶜ = {x | b < x (rank,s)} := by
    rw [Set.preimage_compl,hEvt]
    ext x
    simp
  rw [← hEvt,← hComp]
  have hP (S : Set (Fin 1 → ℝ)) (mS : MeasurableSet S) :
      airyRankedProcessLaw.real (F ⁻¹' S) = (ρ : Measure _).real S := by
    unfold Measure.real
    rw [← Measure.map_apply mF mS,hF]
  rw [hP E mE,hP Eᶜ mE.compl]
  have h0 : Tendsto (fun n ↦ (ρn n : Measure _).real E) atTop (𝓝 ((ρ : Measure _).real E)) :=
    tendsto_hermiteSoftEdgeRankedLaw_real_Iic T ht id _ _
  have h1 : Tendsto (fun n ↦ (ρn n : Measure _).real Eᶜ) atTop (𝓝 ((ρ : Measure _).real Eᶜ)) := by
    have h := h0.const_sub 1
    simpa only [measureReal_compl mE,probReal_univ] using h
  have hAE := (eventually_ge_atTop rank).mono (fun n hn ↦ finiteHermiteRankTail_le_pgf n rank
    (Nat.lt_succ_of_le hn) s b z w hz₀ hz₁ hw)
  have hl := (hAE.and hLower).mono fun _ h ↦ h.1.1.trans h.2
  have hr := (hAE.and hUpper).mono fun _ h ↦ h.1.2.trans h.2
  exact ⟨le_of_tendsto_of_tendsto (h0.mul_const _) hL hl,
    le_of_tendsto_of_tendsto (h1.mul_const _) hU hr⟩

/-- The one-time ranked Airy law has both Chernoff tails in terms of the
actual Airy trace above the queried cutoff, at arbitrary admissible tilts. -/
theorem airyRankedProcessLaw_oneTime_tilt_tail_trace (rank : ℕ) (s b z w : ℝ)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hw : 1 ≤ w) :
    let A := ∫ x in Ioi b, airyKernel x x
    (airyRankedProcessLaw.real {x | x (rank,s) ≤ b})*z^rank ≤
      Real.exp ((z-1)*A) ∧
    (airyRankedProcessLaw.real {x | b < x (rank,s)})*w^(rank+1) ≤
      Real.exp ((w-1)*A) := by
  intro A
  have hTrace := tendsto_hermiteUpperRayCovariance_trace s b
  exact airyRankedProcessLaw_oneTime_tilt_tail_of_stationary_bounds rank s b z w hz₀ hz₁ hw
    _ _ _ _ ((hTrace.const_mul (z-1)).rexp) ((hTrace.const_mul (w-1)).rexp)
    (Eventually.of_forall fun n ↦ noncollidingOUStationaryLaw_upperRay_pgf_le (n+1) _ z hz₀)
    (Eventually.of_forall fun n ↦ noncollidingOUStationaryLaw_upperRay_pgf_le (n+1) _ w (zero_le_one.trans hw))

/-- The one-time ranked Airy law has Chernoff tails at tilts one half and two. -/
theorem airyRankedProcessLaw_oneTime_tail_trace (rank : ℕ) (s b : ℝ) :
    let A := ∫ x in Ioi b, airyKernel x x
    (airyRankedProcessLaw.real {x | x (rank,s) ≤ b})*(1/2:ℝ)^rank ≤
      Real.exp (-(1/2:ℝ)*A) ∧
    (airyRankedProcessLaw.real {x | b < x (rank,s)})*(2:ℝ)^(rank+1) ≤ Real.exp A := by
  simpa only [show (1/2:ℝ)-1 = -(1/2) by norm_num,
    show (2:ℝ)-1 = 1 by norm_num,one_mul] using
    airyRankedProcessLaw_oneTime_tilt_tail_trace rank s b (1/2) 2
      (by norm_num) (by norm_num) (by norm_num)

end HalfSpaceKPZ.Polymer
