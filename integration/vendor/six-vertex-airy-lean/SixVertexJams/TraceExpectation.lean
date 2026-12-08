import SixVertexJams.TracePartition

open scoped BigOperators

namespace SixVertexJams.Deletion

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem acceptanceMass_eq_trace_sum {N : ℕ} (σ : Configuration N)
    (steps : Fin N → Fin (N + 2)) (l : ℕ) (eta : ℝ) :
    Probe.acceptanceMass σ (Probe.Walk.ofSteps fun r => (steps r).val) l eta =
      ∑ T : AllowedTrace σ, if T.val.offset = l ∧ T.val.Matches steps then
        eta ^ (Probe.contactSites σ T.val.walk T.val.offset).card else 0 := by
  classical
  let walk := Probe.Walk.ofSteps fun r => (steps r).val
  change Probe.acceptanceMass σ walk l eta = _
  by_cases hA : Probe.Admissible σ walk l
  · let T := Trace.ofWalk walk l hA.entrance hA.exit
    have hClip : ∀ k, T.walk.column T.offset k = min (walk.column l k) ((N : ℤ) + 1) :=
      Trace.shifted_ofWalk walk l hA.entrance hA.exit
    have hQ : Probe.Admissible σ T.walk T.offset :=
      (T.admissible_iff_of_shifted_clip σ walk l hClip).mpr hA
    let Q : AllowedTrace σ := ⟨T, hQ⟩
    have hOff : Q.val.offset = l := Trace.ofWalk_offset walk l hA.entrance hA.exit
    have hMatch : Q.val.Matches steps := Trace.ofWalk_matches steps l hA.entrance hA.exit
    rw [Probe.acceptanceMass_eq_of_admissible σ walk l eta hA, Finset.sum_eq_single Q]
    · rw [if_pos ⟨hOff, hMatch⟩, T.contactSites_eq_of_shifted_clip σ walk l hClip]
    · intro R _ hNe
      apply if_neg
      rintro ⟨hOffsets, hMatches⟩
      apply hNe
      apply Subtype.ext
      exact Trace.unique_of_matches steps (hOffsets.trans hOff.symm) hMatches hMatch
    · exact fun h => (h (Finset.mem_univ Q)).elim
  · rw [Probe.acceptanceMass_eq_zero_of_not_admissible σ walk l eta hA]
    symm
    refine Finset.sum_eq_zero fun T _ => if_neg ?_
    rintro ⟨hOff, hMatch⟩
    have hClip : ∀ k, T.val.walk.column T.val.offset k = min (walk.column l k) ((N : ℤ) + 1) := by
      intro k
      simpa only [← hOff] using T.val.shifted_clip_of_matches steps hMatch k
    exact hA ((T.val.admissible_iff_of_shifted_clip σ walk l hClip).mp T.prop)

/-- At a fixed entrance offset, averaging the marks and independent walk
steps is a sum over admissible geometric traces, weighted by their trace
probabilities and contact factors. -/
theorem expectation_acceptanceMass_eq_trace_sum {N : ℕ} (σ : Configuration N)
    (W : Weights) (lam : ℝ) (l : ℕ) (eta : ℝ) :
    (∑ steps : Fin N → Fin (N + 2), Probe.cappedWalkMass W lam N steps *
      Probe.acceptanceMass σ (Probe.Walk.ofSteps fun r => (steps r).val) l eta) =
      ∑ T : AllowedTrace σ, if T.val.offset = l then T.val.matchingProbability W lam *
        eta ^ (Probe.contactSites σ T.val.walk T.val.offset).card else 0 := by
  classical
  simp_rw [acceptanceMass_eq_trace_sum σ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hOff : T.val.offset = l
  · simp only [hOff, true_and, if_true, Trace.matchingProbability, Finset.sum_mul]
    refine Finset.sum_congr rfl fun steps _ => ?_
    by_cases hMatch : T.val.Matches steps <;> simp [hMatch]
  · simp [hOff]

/-- Each admissible trace has exactly one entrance offset in the old grid. -/
theorem sum_offsets_expectation_eq_trace_sum {N : ℕ} (σ : Configuration N)
    (W : Weights) (lam eta : ℝ) (f : ℕ → ℝ) :
    (∑ l ∈ Finset.range N, f l * ∑ steps : Fin N → Fin (N + 2), Probe.cappedWalkMass W lam N steps *
      Probe.acceptanceMass σ (Probe.Walk.ofSteps fun r => (steps r).val) l eta) =
      ∑ T : AllowedTrace σ, f T.val.offset * T.val.matchingProbability W lam *
        eta ^ (Probe.contactSites σ T.val.walk T.val.offset).card := by
  classical
  simp_rw [expectation_acceptanceMass_eq_trace_sum σ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single T.val.offset]
  · simp only [if_true, mul_assoc]
  · intro l _ h
    simp [Ne.symm h]
  · have hOffset : T.val.offset < N := by
      unfold Trace.offset
      have := T.val.startsInside
      omega
    exact fun h => (h (Finset.mem_range.mpr hOffset)).elim

end

end SixVertexJams.Deletion
