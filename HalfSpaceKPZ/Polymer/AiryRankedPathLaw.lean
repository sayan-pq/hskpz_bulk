module

public import HalfSpaceKPZ.Polymer.AiryRankedProcessMoment
public import HalfSpaceKPZ.Polymer.AiryRankedTopLine
public import HalfSpaceKPZ.Polymer.AirySheetEmpiricalUniqueness

/-! # Canonical continuous stationary and parabolic ranked Airy laws -/

noncomputable section

public section

open Filter MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

private theorem exists_airyRankedContinuousPathLaw :
    ∃ μ : Measure (ℕ → C(ℝ,ℝ)), IsProbabilityMeasure μ ∧
      μ.map airyRankedPathEvaluation = airyRankedProcessLaw := by
  obtain ⟨μ,hμ,_⟩ := existsUnique_airyRankedContinuousPathLaw_of_fourthMomentBound
    airyRankedFourthMomentBound_proved
  exact ⟨μ,hμ⟩

/-- The continuous path law with the canonical ranked Airy cylinder laws. -/
def airyRankedContinuousPathLaw : Measure (ℕ → C(ℝ,ℝ)) :=
  exists_airyRankedContinuousPathLaw.choose

instance : IsProbabilityMeasure airyRankedContinuousPathLaw :=
  exists_airyRankedContinuousPathLaw.choose_spec.1

theorem airyRankedContinuousPathLaw_map_eval :
    airyRankedContinuousPathLaw.map airyRankedPathEvaluation = airyRankedProcessLaw :=
  exists_airyRankedContinuousPathLaw.choose_spec.2

/-- The stationary continuous ensemble retains the exact eighth-moment
bounds of its cylinder law. -/
theorem airyRankedContinuousPathLaw_eighthMoment (rank : ℕ) (s t : ℝ) :
    Integrable (fun f : ℕ → C(ℝ,ℝ) ↦ (f rank s-f rank t)^8) airyRankedContinuousPathLaw ∧
    (∫ f : ℕ → C(ℝ,ℝ), (f rank s-f rank t)^8 ∂airyRankedContinuousPathLaw) ≤
      (549755814016*ouLocalAbsMomentConstant 4)*dist s t^4 := by
  let F (x : ℕ × ℝ → ℝ) := (x (rank,s)-x (rank,t))^8
  have mF : Measurable F := ((measurable_pi_apply (rank,s)).sub
    (measurable_pi_apply (rank,t))).pow_const 8
  obtain ⟨hI,hB⟩ := airyRankedProcess_eighthMoment rank s t
  rw [← airyRankedContinuousPathLaw_map_eval] at hI hB
  refine ⟨(integrable_map_measure mF.aestronglyMeasurable
    measurable_airyRankedPathEvaluation.aemeasurable).mp hI,?_⟩
  rw [integral_map measurable_airyRankedPathEvaluation.aemeasurable mF.aestronglyMeasurable] at hB
  exact hB

private def airyRankedParabola : C(ℝ,ℝ) := ⟨fun s ↦ s^2,continuous_id.pow 2⟩

/-- Apply the same parabolic shift on every continuous Airy line. -/
def parabolicAiryRankedPathShift (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  f i-airyRankedParabola

theorem measurable_parabolicAiryRankedPathShift : Measurable parabolicAiryRankedPathShift :=
  Measurable.of_eval fun i ↦ by
    unfold parabolicAiryRankedPathShift
    exact (measurable_pi_apply (X := fun _ : ℕ ↦ C(ℝ,ℝ)) i).sub_const airyRankedParabola

/-- The continuous Airy ensemble in parabolic last-passage coordinates. -/
def parabolicAiryRankedPathLaw : Measure (ℕ → C(ℝ,ℝ)) :=
  airyRankedContinuousPathLaw.map parabolicAiryRankedPathShift

theorem parabolicAiryRankedPathLaw_eq_map :
    parabolicAiryRankedPathLaw = airyRankedContinuousPathLaw.map parabolicAiryRankedPathShift := by
  rw [parabolicAiryRankedPathLaw]

theorem parabolicAiryRankedPathShift_apply (f : ℕ → C(ℝ,ℝ)) (i : ℕ) (t : ℝ) :
    parabolicAiryRankedPathShift f i t = f i t-t^2 := by
  simp [parabolicAiryRankedPathShift,airyRankedParabola]

instance : IsProbabilityMeasure parabolicAiryRankedPathLaw :=
  (Measure.isProbabilityMeasure_map_iff
    measurable_parabolicAiryRankedPathShift.aemeasurable).mpr inferInstance

/-- The shifted continuous ensemble retains every ranked cylinder law
with the exact deterministic parabola subtracted at each coordinate. -/
theorem parabolicAiryRankedPathLaw_map_eval :
    parabolicAiryRankedPathLaw.map airyRankedPathEvaluation =
      airyRankedProcessLaw.map (fun x : ℕ × ℝ → ℝ ↦ fun p ↦ x p-p.2^2) := by
  let P (x : ℕ × ℝ → ℝ) (p : ℕ × ℝ) := x p-p.2^2
  have mP : Measurable P := Measurable.of_eval fun p ↦ (measurable_pi_apply p).sub_const _
  have h : airyRankedPathEvaluation ∘ parabolicAiryRankedPathShift = P ∘ airyRankedPathEvaluation := rfl
  rw [parabolicAiryRankedPathLaw,Measure.map_map measurable_airyRankedPathEvaluation
    measurable_parabolicAiryRankedPathShift,h,← Measure.map_map mP measurable_airyRankedPathEvaluation,
    airyRankedContinuousPathLaw_map_eval]

/-- The top row of the parabolic continuous ensemble, after restoring
its parabola, is the canonical stationary Airy top process. -/
theorem parabolicAiryRankedPathLaw_map_stationaryTopLine :
    parabolicAiryRankedPathLaw.map stationaryTopLineOfParabolicEnsemble = airyTopLineProcessLaw := by
  let R (x : ℕ × ℝ → ℝ) (s : ℝ) := x (0,s)
  have mR : Measurable R := Measurable.of_eval fun s ↦ measurable_pi_apply (0,s)
  have mTop : Measurable stationaryTopLineOfParabolicEnsemble :=
    Measurable.of_eval fun y ↦ ((ContinuousMap.measurable_eval y).comp
      (measurable_pi_apply (0:ℕ))).add_const _
  have h : stationaryTopLineOfParabolicEnsemble ∘ parabolicAiryRankedPathShift =
      R ∘ airyRankedPathEvaluation := by
    funext f y
    change f 0 y-y^2+y^2 = f 0 y
    exact sub_add_cancel _ _
  rw [parabolicAiryRankedPathLaw,Measure.map_map mTop measurable_parabolicAiryRankedPathShift,h,
    ← Measure.map_map mR measurable_airyRankedPathEvaluation,airyRankedContinuousPathLaw_map_eval]
  exact airyRankedProcessLaw_map_topLine

/-- The parabolic Airy law is supported on families ordered by rank at
every real time. -/
theorem ae_parabolicAiryRankedPathLaw_rank_order :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ s : ℝ, Antitone (fun i ↦ f i s) := by
  let S : Set (ℕ → C(ℝ,ℝ)) := {f | ∀ s : ℝ, Antitone (fun i ↦ f i s)}
  have hS : MeasurableSet S := by
    let E (q : ℚ) (i j : ℕ) : Set (ℕ → C(ℝ,ℝ)) :=
      {f | i ≤ j → f j (q:ℝ) ≤ f i (q:ℝ)}
    have e : S = ⋂ q : ℚ, ⋂ i : ℕ, ⋂ j : ℕ, E q i j := by
      ext f
      simp only [S,E,mem_ofPred_eq,mem_iInter]
      constructor
      · intro h q i j hij
        exact h (q:ℝ) hij
      · intro h s i j hij
        exact Rat.denseRange_cast.induction_on s (isClosed_le (f j).continuous (f i).continuous)
          (fun q ↦ h q i j hij)
    rw [e]
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i ≤ j
    · have hm : MeasurableSet {f : ℕ → C(ℝ,ℝ) | f j (q:ℝ) ≤ f i (q:ℝ)} :=
        measurableSet_le ((ContinuousMap.measurable_eval (q:ℝ)).comp (measurable_pi_apply j))
          ((ContinuousMap.measurable_eval (q:ℝ)).comp (measurable_pi_apply i))
      simpa [E,hij] using hm
    · simp [E,hij]
  change ∀ᵐ f ∂airyRankedContinuousPathLaw.map parabolicAiryRankedPathShift, f ∈ S
  apply (ae_map_iff measurable_parabolicAiryRankedPathShift.aemeasurable (p := fun f ↦ f ∈ S) hS).2
  filter_upwards [ae_airyRankedContinuousPath_rank_order airyRankedContinuousPathLaw_map_eval] with f hf
  intro s i j hij
  change f j s-s^2 ≤ f i s-s^2
  exact sub_le_sub_right (hf s hij) _

end HalfSpaceKPZ.Polymer
