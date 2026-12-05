module

public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Polymer.NoncollidingOUPathReversal
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Time reflection of the canonical ranked Airy ensemble -/

noncomputable section
public section

open Filter MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

private def reflectTimes {m : ℕ} (t : Fin (m+1) → ℝ) (j : Fin (m+1)) : ℝ := -t j.rev

private theorem strictMono_reflectTimes {m : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t) :
    StrictMono (reflectTimes t) := fun _ _ h ↦ neg_lt_neg (ht (Fin.rev_lt_rev.mpr h))

private theorem airyRankedFiniteLaw_reflectTimes {m q : ℕ} (t : Fin (m+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (m+1)) (i : Fin q → ℕ) :
    airyRankedFiniteLaw (reflectTimes t) (strictMono_reflectTimes ht) (fun j ↦ (s j).rev) i =
      airyRankedFiniteLaw t ht s i := by
  have hLaw (n : ℕ) :
      hermiteSoftEdgeRankedLaw n (reflectTimes t) (strictMono_reflectTimes ht) (fun j ↦ (s j).rev) i =
        hermiteSoftEdgeRankedLaw n t ht s i := by
    let r := hermiteSoftEdgeCorrelations n t ht
    let r' := hermiteSoftEdgeCorrelations n (reflectTimes t) (strictMono_reflectTimes ht)
    have hR (j : Fin m) : r' j.val = r j.rev.val := by
      apply Subtype.ext
      unfold r r' hermiteSoftEdgeCorrelations
      rw [dite_eq_left (Nat.succ_lt_succ j.isLt),dite_eq_left (Nat.succ_lt_succ j.rev.isLt)]
      change Real.exp (-(hermiteSoftEdgeTimeMesh (n+1)*(reflectTimes t j.succ-reflectTimes t j.castSucc))) =
        Real.exp (-(hermiteSoftEdgeTimeMesh (n+1)*(t j.rev.succ-t j.rev.castSucc)))
      simp only [reflectTimes,Fin.rev_castSucc,Fin.rev_succ,neg_sub_neg]
    let F (a : Fin (m+1) → Fin (n+1) → ℝ) (j : Fin q) : ℝ :=
      if h : i j < n+1 then orderedConfiguration (fun l ↦ (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ *
        (a (s j).rev l - 2*Real.sqrt ((n+1:ℕ):ℝ))) ⟨i j,h⟩ else 0
    have mF : Measurable F := by
      apply Measurable.of_eval
      intro j
      by_cases hj : i j < n+1
      · simp only [F,dite_eq_left hj]
        change Measurable ((fun f : Fin (n+1) → ℝ ↦ f ⟨i j,hj⟩) ∘ orderedConfiguration ∘
          (fun a : Fin (m+1) → Fin (n+1) → ℝ ↦ fun l ↦ (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ *
            (a (s j).rev l-2*Real.sqrt ((n+1:ℕ):ℝ))))
        apply (measurable_pi_apply _).comp (measurable_orderedConfiguration.comp ?_)
        apply Measurable.of_eval
        intro l
        have mL : Measurable (fun a : Fin (m+1) → Fin (n+1) → ℝ ↦ a (s j).rev l) :=
          (measurable_pi_apply l).comp (measurable_pi_apply (s j).rev)
        exact (mL.sub_const _).const_mul _
      · simp only [F,dite_eq_right hj,measurable_const]
    let P (a : ℕ → Fin (n+1) → ℝ) (j : Fin (m+1)) := a j.val
    let Q (a : ℕ → Fin (n+1) → ℝ) (j : Fin (m+1)) := a j.rev.val
    have mP : Measurable P := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have mQ : Measurable Q := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hP : F ∘ P = hermiteSoftEdgeRankedObservation n (fun j ↦ (s j).rev) i := rfl
    have hQ : F ∘ Q = hermiteSoftEdgeRankedObservation n s i := by
      funext a j
      simp only [Function.comp_apply,F,Q,hermiteSoftEdgeRankedObservation,Fin.rev_rev]
      rfl
    apply ProbabilityMeasure.toMeasure_injective
    change (noncollidingOUChain _ r').map _ = (noncollidingOUChain _ r).map _
    rw [← hP,← hQ,← Measure.map_map mF mP,← Measure.map_map mF mQ,
      noncollidingOUChain_map_prefix_reverse_of_correlations (n+1) m r r' hR]
  exact tendsto_nhds_unique (tendsto_hermiteSoftEdgeRankedLaw _ (strictMono_reflectTimes ht) _ i)
    ((tendsto_hermiteSoftEdgeRankedLaw t ht s i).congr fun n ↦ (hLaw n).symm)

private theorem map_airyRankedProcessLaw_reflectTime :
    airyRankedProcessLaw.map (fun f (p : ℕ × ℝ) ↦ f (p.1,-p.2)) = airyRankedProcessLaw := by
  let U (f : ℕ × ℝ → ℝ) (p : ℕ × ℝ) := f (p.1,-p.2)
  have mU : Measurable U := Measurable.of_eval fun p ↦ measurable_pi_apply (p.1,-p.2)
  have hProj : IsProjectiveLimit (airyRankedProcessLaw.map U)
      (fun S ↦ (airyRankedFinsetLaw S : Measure (S → ℝ))) := by
    intro S
    let g (x : Fin S.card → ℝ) (p : S) := x (S.equivFin p)
    let H (x : ℕ × ℝ → ℝ) (j : Fin S.card) :=
      x (rankedRanks S j,-rankedTimes S (rankedQueries S j))
    have mg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have mH : Measurable H := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hEq : S.restrict ∘ U = g ∘ H := by
      funext x p
      have hTime : rankedTimes S (rankedTimeLabel S p) = p.val.2 := by
        unfold rankedTimes rankedTimeLabel
        rw [OrderIso.apply_symm_apply]
      change x (p.val.1,-p.val.2) = x ((S.equivFin.symm (S.equivFin p)).val.1,
        -rankedTimes S (rankedTimeLabel S (S.equivFin.symm (S.equivFin p))))
      rw [Equiv.symm_apply_apply,hTime]
    rw [Measure.map_map S.measurable_restrict mU,hEq,← Measure.map_map mg mH]
    have hH := airyRankedProcessLaw_map_eval (reflectTimes (rankedTimes S))
      (strictMono_reflectTimes (strictMono_rankedTimes S)) (fun j ↦ (rankedQueries S j).rev) (rankedRanks S)
    simp only [reflectTimes,Fin.rev_rev] at hH
    rw [show airyRankedProcessLaw.map H = _ from hH,
      airyRankedFiniteLaw_reflectTimes _ (strictMono_rankedTimes S)]
    rfl
  exact hProj.unique airyRankedProcessLaw_map_finset

/-- Reflect time on every line. -/
@[expose] def lineEnsembleReflectTime (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  (f i).comp ⟨fun t ↦ -t,continuous_neg⟩

theorem continuous_lineEnsembleReflectTime : Continuous lineEnsembleReflectTime :=
  continuous_pi fun i ↦ (ContinuousMap.continuous_precomp _).comp (continuous_apply i)

/-- The canonical continuous ranked Airy law is invariant under time reflection. -/
theorem map_airyRankedContinuousPathLaw_reflectTime :
    airyRankedContinuousPathLaw.map lineEnsembleReflectTime = airyRankedContinuousPathLaw := by
  let U (f : ℕ × ℝ → ℝ) (p : ℕ × ℝ) := f (p.1,-p.2)
  have mF := continuous_lineEnsembleReflectTime.measurable
  have mU : Measurable U := Measurable.of_eval fun p ↦ measurable_pi_apply (p.1,-p.2)
  obtain ⟨μ,hμ,hUnique⟩ := existsUnique_airyRankedContinuousPathLaw_of_fourthMomentBound
    airyRankedFourthMomentBound_proved
  have hEq : airyRankedPathEvaluation ∘ lineEnsembleReflectTime = U ∘ airyRankedPathEvaluation := rfl
  have hEval : (airyRankedContinuousPathLaw.map lineEnsembleReflectTime).map airyRankedPathEvaluation =
      airyRankedProcessLaw := by
    rw [Measure.map_map measurable_airyRankedPathEvaluation mF,hEq,
      ← Measure.map_map mU measurable_airyRankedPathEvaluation,airyRankedContinuousPathLaw_map_eval]
    exact map_airyRankedProcessLaw_reflectTime
  exact (hUnique _ ⟨Measure.isProbabilityMeasure_map_iff mF.aemeasurable |>.mpr inferInstance,hEval⟩).trans
    (hUnique _ ⟨inferInstance,airyRankedContinuousPathLaw_map_eval⟩).symm

/-- Reflection preserves the parabolic law because the added parabola is even. -/
theorem map_parabolicAiryRankedPathLaw_reflectTime :
    parabolicAiryRankedPathLaw.map lineEnsembleReflectTime = parabolicAiryRankedPathLaw := by
  let S := parabolicAiryRankedPathShift
  have hEq : lineEnsembleReflectTime ∘ S = S ∘ lineEnsembleReflectTime := by
    funext f i
    ext t
    change S f i (-t) = S (lineEnsembleReflectTime f) i t
    simp only [S,parabolicAiryRankedPathShift_apply,neg_sq,lineEnsembleReflectTime,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
  rw [parabolicAiryRankedPathLaw_eq_map,Measure.map_map continuous_lineEnsembleReflectTime.measurable
    measurable_parabolicAiryRankedPathShift,hEq,← Measure.map_map measurable_parabolicAiryRankedPathShift
    continuous_lineEnsembleReflectTime.measurable,map_airyRankedContinuousPathLaw_reflectTime]

end HalfSpaceKPZ.Polymer
