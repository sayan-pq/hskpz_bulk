module

public import HalfSpaceKPZ.Polymer.AiryRankedProcess
public import HalfSpaceKPZ.Polymer.AiryTopLineContinuity
import HalfSpaceKPZ.Probability.LpIncrementTails

/-! # Continuous versions of all ranked Airy lines -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A rankwise fourth moment estimate of order two in the time separation. -/
@[expose] def AiryRankedFourthMomentBound : Prop :=
  ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
    Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (i,s)-x (i,t))^4) airyRankedProcessLaw ∧
      (∫ x : ℕ × ℝ → ℝ, (x (i,s)-x (i,t))^4 ∂airyRankedProcessLaw) ≤ C * dist s t ^ 2

private theorem exists_airyRankedContinuousModification (hM : AiryRankedFourthMomentBound) :
    ∃ Q : (ℕ × ℝ → ℝ) → ℕ → C(ℝ,ℝ), Measurable Q ∧ ∀ i s,
      (fun x ↦ Q x i s) =ᵐ[airyRankedProcessLaw] (fun x ↦ x (i,s)) := by
  let R (i : ℕ) (x : ℕ × ℝ → ℝ) (s : ℝ) := x (i,s)
  let ν (i : ℕ) := airyRankedProcessLaw.map (R i)
  have mR (i : ℕ) : Measurable (R i) := Measurable.of_eval fun t ↦ measurable_pi_apply (i,t)
  have hBound (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      Integrable (fun x : ℝ → ℝ ↦ (x s-x t)^4) (ν i) ∧
        (∫ x, (x s-x t)^4 ∂ν i) ≤ C * dist s t ^ 2 := by
    obtain ⟨C,hC,h⟩ := hM i
    refine ⟨C,hC,fun s t ↦ ?_⟩
    have mf : Measurable (fun x : ℝ → ℝ ↦ (x s-x t)^4) :=
      ((measurable_pi_apply s).sub (measurable_pi_apply t)).pow_const _
    refine ⟨(integrable_map_measure mf.aestronglyMeasurable (mR i).aemeasurable).2 (h s t).1,?_⟩
    rw [show ν i = airyRankedProcessLaw.map (R i) from rfl,
      integral_map (mR i).aemeasurable mf.aestronglyMeasurable]
    exact (h s t).2
  have hC (i : ℕ) : ∃ U : (ℝ → ℝ) → C(ℝ,ℝ), Measurable U ∧
      ∀ s, (fun x ↦ U x s) =ᵐ[ν i] (fun x ↦ x s) := by
    obtain ⟨C,hC,h⟩ := hBound i
    apply exists_continuousPath_of_quartic_increment_tail (C := 16*C) (by positivity)
    intro s t r hr
    have hhalf : 0 < r/2 := by positivity
    have hm := measure_lt_dist_le_of_integrable_evenPow 2 (h s t).1 hhalf
    have hS : {x : ℝ → ℝ | r ≤ |x s-x t|} ⊆ {x | r/2 < dist (x s) (x t)} := by
      intro x hx
      change r/2 < dist (x s) (x t)
      rw [Real.dist_eq]
      exact (show r/2 < r by linarith).trans_le hx
    refine (measure_mono hS).trans (hm.trans (ENNReal.ofReal_le_ofReal ?_))
    norm_num only at *
    calc
      _ ≤ C * dist s t ^ 2 / (r/2)^4 :=
        div_le_div_of_nonneg_right (h s t).2 (by positivity)
      _ = _ := by ring
  choose U mU hU using hC
  let Q (x : ℕ × ℝ → ℝ) (i : ℕ) := U i (R i x)
  refine ⟨Q,Measurable.of_eval (fun i ↦ (mU i).comp (mR i)),fun i s ↦ ?_⟩
  exact ae_of_ae_map (mR i).aemeasurable (hU i s)

/-- Read the coordinates of a countable family of continuous lines. -/
@[expose] def airyRankedPathEvaluation (f : ℕ → C(ℝ,ℝ)) (p : ℕ × ℝ) : ℝ := f p.1 p.2

theorem measurable_airyRankedPathEvaluation : Measurable airyRankedPathEvaluation :=
  Measurable.of_eval (fun p ↦ (ContinuousMap.measurable_eval p.2).comp (measurable_pi_apply p.1))

private theorem measure_eq_of_map_airyRankedPathEvaluation_eq {μ ν : Measure (ℕ → C(ℝ,ℝ))}
    (h : μ.map airyRankedPathEvaluation = ν.map airyRankedPathEvaluation) : μ = ν := by
  have hcomap : MeasurableSpace.comap airyRankedPathEvaluation inferInstance =
      (inferInstance : MeasurableSpace (ℕ → C(ℝ,ℝ))) := by
    refine le_antisymm measurable_airyRankedPathEvaluation.comap_le ?_
    change MeasurableSpace.pi ≤ MeasurableSpace.comap airyRankedPathEvaluation inferInstance
    rw [MeasurableSpace.pi]
    apply iSup_le
    intro i
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_iSup]
    apply iSup_le
    intro s
    rw [MeasurableSpace.comap_comp]
    have he : @Measurable _ _ (MeasurableSpace.comap airyRankedPathEvaluation inferInstance) _
        airyRankedPathEvaluation := Measurable.of_comap_le le_rfl
    exact ((measurable_pi_apply (i,s)).comp he).comap_le
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap airyRankedPathEvaluation inferInstance] S := by
    rw [hcomap]
    exact hS
  obtain ⟨A,hA,rfl⟩ := (MeasurableSpace.measurableSet_comap (f := airyRankedPathEvaluation)).mp hS'
  rw [← Measure.map_apply measurable_airyRankedPathEvaluation hA,h,
    Measure.map_apply measurable_airyRankedPathEvaluation hA]

/-- Rankwise fourth moment bounds give a unique joint probability law
on countably many continuous paths with the exact Airy cylinder law. -/
theorem existsUnique_airyRankedContinuousPathLaw_of_fourthMomentBound (h : AiryRankedFourthMomentBound) :
    ∃! μ : Measure (ℕ → C(ℝ,ℝ)), IsProbabilityMeasure μ ∧
      μ.map airyRankedPathEvaluation = airyRankedProcessLaw := by
  obtain ⟨Q,mQ,hQ⟩ := exists_airyRankedContinuousModification h
  let ν := airyRankedProcessLaw.map Q
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mQ.aemeasurable).2 inferInstance
  have hMap : ν.map airyRankedPathEvaluation = airyRankedProcessLaw := by
    have hProj : IsProjectiveLimit (ν.map airyRankedPathEvaluation)
        (fun S ↦ (airyRankedFinsetLaw S : Measure (S → ℝ))) := by
      intro S
      dsimp only [ν]
      rw [Measure.map_map S.measurable_restrict measurable_airyRankedPathEvaluation,
        Measure.map_map (S.measurable_restrict.comp measurable_airyRankedPathEvaluation) mQ,
        ← airyRankedProcessLaw_map_finset S]
      apply Measure.map_congr
      filter_upwards [ae_all_iff.mpr (fun p : S ↦ hQ p.val.1 p.val.2)] with x hx
      funext p
      exact hx p
    exact hProj.unique airyRankedProcessLaw_map_finset
  exact ⟨ν,⟨inferInstance,hMap⟩,fun μ hμ ↦ measure_eq_of_map_airyRankedPathEvaluation_eq (hμ.2.trans hMap.symm)⟩

private theorem airyRankedProcessLaw_ae_ranked (t : ℝ) {i j : ℕ} (hij : i ≤ j) :
    ∀ᵐ x ∂airyRankedProcessLaw, x (j,t) ≤ x (i,t) := by
  let t' (_ : Fin 1) := t
  have ht : StrictMono t' := fun a b hab ↦ (hab.ne (Subsingleton.elim a b)).elim
  let s (_ : Fin 2) : Fin 1 := 0
  let r : Fin 2 → ℕ := Fin.cases i (fun _ ↦ j)
  let A : Set (Fin 2 → ℝ) := {x | x 1 ≤ x 0}
  have hA : IsClosed A := isClosed_le (continuous_apply 1) (continuous_apply 0)
  have hFull : ∀ᶠ n in atTop, (hermiteSoftEdgeRankedLaw n t' ht s r : Measure (Fin 2 → ℝ)) A = 1 := by
    filter_upwards [eventually_ge_atTop j] with n hn
    change ((noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t' ht)).map
      (hermiteSoftEdgeRankedObservation n s r)) A = 1
    rw [Measure.map_apply (measurable_hermiteSoftEdgeRankedObservation n s r) hA.measurableSet]
    have hUniv : hermiteSoftEdgeRankedObservation n s r ⁻¹' A = univ := by
      apply Set.eq_univ_of_forall
      intro ω
      change hermiteSoftEdgeRankedObservation n s r ω 1 ≤ hermiteSoftEdgeRankedObservation n s r ω 0
      have hj : r 1 < n+1 := Nat.lt_succ_of_le hn
      have hi : r 0 < n+1 := Nat.lt_succ_of_le (hij.trans hn)
      rw [hermiteSoftEdgeRankedObservation,dite_eq_left hj,hermiteSoftEdgeRankedObservation,dite_eq_left hi]
      exact antitone_orderedConfiguration _ (show (⟨i,hi⟩ : Fin (n+1)) ≤ ⟨j,hj⟩ from hij)
    rw [hUniv,measure_univ]
  have hLim : Tendsto (fun n ↦ (hermiteSoftEdgeRankedLaw n t' ht s r : Measure (Fin 2 → ℝ)) A)
      atTop (𝓝 1) := tendsto_const_nhds.congr' (hFull.mono fun _ h ↦ h.symm)
  have hBound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (tendsto_hermiteSoftEdgeRankedLaw t' ht s r) hA
  rw [hLim.limsup_eq] at hBound
  have hMass : (airyRankedFiniteLaw t' ht s r : Measure (Fin 2 → ℝ)) A = 1 :=
    le_antisymm prob_le_one hBound
  let f (x : ℕ × ℝ → ℝ) (a : Fin 2) := x (r a,t' (s a))
  have mf : Measurable f := Measurable.of_eval fun a ↦ measurable_pi_apply (r a,t' (s a))
  have hMap := airyRankedProcessLaw_map_eval t' ht s r
  change airyRankedProcessLaw.map f = _ at hMap
  have hAE : ∀ᵐ x ∂airyRankedProcessLaw.map f, x ∈ A := by
    rw [hMap]
    exact (mem_ae_iff_prob_eq_one hA.measurableSet).mpr hMass
  exact ae_of_ae_map mf.aemeasurable hAE

/-- Every continuous realization of the ranked Airy law is supported on
paths ordered by rank at all real times simultaneously. -/
theorem ae_airyRankedContinuousPath_rank_order {μ : Measure (ℕ → C(ℝ,ℝ))}
    (hμ : μ.map airyRankedPathEvaluation = airyRankedProcessLaw) :
    ∀ᵐ f ∂μ, ∀ s : ℝ, Antitone (fun i ↦ f i s) := by
  have hRat (i j : ℕ) (q : ℚ) : ∀ᵐ f ∂μ, i ≤ j → f j (q:ℝ) ≤ f i (q:ℝ) := by
    by_cases hij : i ≤ j
    · have h := airyRankedProcessLaw_ae_ranked (q:ℝ) hij
      rw [← hμ] at h
      exact (ae_of_ae_map measurable_airyRankedPathEvaluation.aemeasurable h).mono fun _ hf _ ↦ hf
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  filter_upwards [ae_all_iff.mpr (fun i : ℕ ↦ ae_all_iff.mpr (fun j : ℕ ↦
    ae_all_iff.mpr (hRat i j)))] with f hf
  intro s i j hij
  exact Rat.denseRange_cast.induction_on s (isClosed_le (f j).continuous (f i).continuous)
    (fun q ↦ hf i j q hij)

end HalfSpaceKPZ.Polymer
