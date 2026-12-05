module

public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Spatial stationarity of the whole ranked Airy ensemble -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem airyRankedFiniteLaw_add_times {k q : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (a : ℝ) (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) :
    airyRankedFiniteLaw (fun j ↦ a+t j) (fun _ _ h ↦ add_lt_add_right (ht h) a) s i =
      airyRankedFiniteLaw t ht s i := by
  let t' (j : Fin (k+1)) := a+t j
  have ht' : StrictMono t' := fun _ _ h ↦ add_lt_add_right (ht h) a
  have hCorr (n : ℕ) : hermiteSoftEdgeCorrelations n t' ht' = hermiteSoftEdgeCorrelations n t ht := by
    funext j
    unfold hermiteSoftEdgeCorrelations
    split_ifs with hj
    · apply Subtype.ext
      simp only [t',add_sub_add_left_eq_sub]
    · rfl
  have hLaw (n : ℕ) : hermiteSoftEdgeRankedLaw n t' ht' s i = hermiteSoftEdgeRankedLaw n t ht s i := by
    apply ProbabilityMeasure.toMeasure_injective
    change (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t' ht')).map _ =
      (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map _
    rw [hCorr]
  exact tendsto_nhds_unique (tendsto_hermiteSoftEdgeRankedLaw t' ht' s i)
    ((tendsto_hermiteSoftEdgeRankedLaw t ht s i).congr fun n ↦ (hLaw n).symm)

private theorem map_airyRankedProcessLaw_translate (a : ℝ) :
    airyRankedProcessLaw.map (fun f (p : ℕ × ℝ) ↦ f (p.1,a+p.2)) = airyRankedProcessLaw := by
  let U (f : ℕ × ℝ → ℝ) (p : ℕ × ℝ) := f (p.1,a+p.2)
  have mU : Measurable U := Measurable.of_eval fun p ↦ measurable_pi_apply (p.1,a+p.2)
  have hProj : IsProjectiveLimit (airyRankedProcessLaw.map U)
      (fun S ↦ (airyRankedFinsetLaw S : Measure (S → ℝ))) := by
    intro S
    let g (x : Fin S.card → ℝ) (p : S) := x (S.equivFin p)
    let H (x : ℕ × ℝ → ℝ) (j : Fin S.card) :=
      x (rankedRanks S j,a+rankedTimes S (rankedQueries S j))
    have mg : Measurable g := Measurable.of_eval fun p ↦ measurable_pi_apply (S.equivFin p)
    have mH : Measurable H := Measurable.of_eval fun j ↦ measurable_pi_apply _
    have hEq : S.restrict ∘ U = g ∘ H := by
      funext x p
      have hTime : rankedTimes S (rankedTimeLabel S p) = p.val.2 := by
        unfold rankedTimes rankedTimeLabel
        rw [OrderIso.apply_symm_apply]
      change x (p.val.1,a+p.val.2) = x ((S.equivFin.symm (S.equivFin p)).val.1,
        a+rankedTimes S (rankedTimeLabel S (S.equivFin.symm (S.equivFin p))))
      rw [Equiv.symm_apply_apply,hTime]
    rw [Measure.map_map S.measurable_restrict mU,hEq,← Measure.map_map mg mH]
    rw [show airyRankedProcessLaw.map H = _ from airyRankedProcessLaw_map_eval
      (fun j ↦ a+rankedTimes S j) (fun _ _ h ↦ add_lt_add_right (strictMono_rankedTimes S h) a)
      (rankedQueries S) (rankedRanks S),airyRankedFiniteLaw_add_times]
    rfl
  have hBase : IsProjectiveLimit airyRankedProcessLaw (fun S ↦ (airyRankedFinsetLaw S : Measure (S → ℝ))) :=
    airyRankedProcessLaw_map_finset
  exact hProj.unique hBase

/-- Translate every spatial path in a ranked stationary ensemble. -/
def airyRankedPathTranslate (a : ℝ) (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  (f i).comp ⟨fun t ↦ a+t,continuous_const.add continuous_id⟩

theorem continuous_airyRankedPathTranslate (a : ℝ) : Continuous (airyRankedPathTranslate a) :=
  continuous_pi fun i ↦ (ContinuousMap.continuous_precomp _).comp (continuous_apply i)

/-- The exact law of the complete continuous ranked ensemble is invariant
under a common spatial translation of every line. -/
theorem map_airyRankedContinuousPathLaw_translate (a : ℝ) :
    airyRankedContinuousPathLaw.map (airyRankedPathTranslate a) = airyRankedContinuousPathLaw := by
  let F := airyRankedPathTranslate a
  let U (f : ℕ × ℝ → ℝ) (p : ℕ × ℝ) := f (p.1,a+p.2)
  have mF : Measurable F := (continuous_airyRankedPathTranslate a).measurable
  have mU : Measurable U := Measurable.of_eval fun p ↦ measurable_pi_apply (p.1,a+p.2)
  obtain ⟨μ,hμ,hUnique⟩ := existsUnique_airyRankedContinuousPathLaw_of_fourthMomentBound
    airyRankedFourthMomentBound_proved
  have hEq : airyRankedPathEvaluation ∘ F = U ∘ airyRankedPathEvaluation := rfl
  have hEval : (airyRankedContinuousPathLaw.map F).map airyRankedPathEvaluation = airyRankedProcessLaw := by
    rw [Measure.map_map measurable_airyRankedPathEvaluation mF,hEq,
      ← Measure.map_map mU measurable_airyRankedPathEvaluation,airyRankedContinuousPathLaw_map_eval]
    exact map_airyRankedProcessLaw_translate a
  exact (hUnique _ ⟨Measure.isProbabilityMeasure_map_iff mF.aemeasurable |>.mpr inferInstance,hEval⟩).trans
    (hUnique _ ⟨inferInstance,airyRankedContinuousPathLaw_map_eval⟩).symm

/-- Translate the parabolic ensemble and restore the parabola at the new origin. -/
def parabolicAiryRankedPathTranslate (a : ℝ) (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  airyRankedPathTranslate a f i+⟨fun t ↦ 2*a*t+a^2,
    (continuous_const.mul continuous_id).add continuous_const⟩

theorem parabolicAiryRankedPathTranslate_apply (a : ℝ) (f : ℕ → C(ℝ,ℝ)) (i : ℕ) (t : ℝ) :
    parabolicAiryRankedPathTranslate a f i t = f i (a+t) + (2*a*t+a^2) := by
  unfold parabolicAiryRankedPathTranslate airyRankedPathTranslate
  rfl

theorem continuous_parabolicAiryRankedPathTranslate (a : ℝ) :
    Continuous (parabolicAiryRankedPathTranslate a) :=
  continuous_pi fun i ↦ ((continuous_apply i).comp (continuous_airyRankedPathTranslate a)).add continuous_const

/-- The common spatial translation with its exact parabolic correction
preserves the law of all parabolic Airy ranks together. -/
theorem map_parabolicAiryRankedPathLaw_translate (a : ℝ) :
    parabolicAiryRankedPathLaw.map (parabolicAiryRankedPathTranslate a) = parabolicAiryRankedPathLaw := by
  let S := parabolicAiryRankedPathShift
  let U := airyRankedPathTranslate a
  let V := parabolicAiryRankedPathTranslate a
  have hEq : V ∘ S = S ∘ U := by
    funext f i
    ext t
    change S f i (a+t)+ (2*a*t+a^2) = S (U f) i t
    rw [parabolicAiryRankedPathShift_apply,parabolicAiryRankedPathShift_apply]
    change f i (a+t)-(a+t)^2+(2*a*t+a^2) = f i (a+t)-t^2
    ring
  have mU := (continuous_airyRankedPathTranslate a).measurable
  have mV := (continuous_parabolicAiryRankedPathTranslate a).measurable
  have mS := measurable_parabolicAiryRankedPathShift
  rw [parabolicAiryRankedPathLaw_eq_map,Measure.map_map mV mS,hEq,← Measure.map_map mS mU]
  rw [map_airyRankedContinuousPathLaw_translate]

end HalfSpaceKPZ.Polymer
