import AggarwalHuang.GapObservations

/-!
# Reconstructing endpoint profiles from adjacent gaps

This is the fixed-time reconstruction used in Section 20.1. Subtracting
the bottom sampled value from each height makes the profile a continuous
function of the adjacent gaps.
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams.LineEnsemble
open scoped BigOperators

noncomputable section

def prefixGapSum {k : ℕ} (d : Fin k → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, if h : i < k then d ⟨i,h⟩ else 0

def reconstructAnchoredProfile {k : ℕ} (d : Fin k → ℝ) (j : Fin (k+1)) : ℝ :=
  prefixGapSum d k - prefixGapSum d j.val

/-- Record the first `k+1` heights at a time relative to the bottom
sampled height, with an optional common scale factor. -/
def anchoredProfile (scale t : ℝ) (k : ℕ) (L : Ensemble) (j : Fin (k+1)) : ℝ :=
  scale * (L j.val t - L k t)

private theorem continuous_prefixGapSum (k m : ℕ) :
    Continuous (fun d : Fin k → ℝ => prefixGapSum d m) := by
  apply continuous_finsetSum
  intro i _
  by_cases hi : i < k
  · simpa only [dif_pos hi] using (continuous_apply (⟨i,hi⟩ : Fin k))
  · simpa only [dif_neg hi] using (continuous_const : Continuous (fun _ : Fin k → ℝ => (0 : ℝ)))

theorem continuous_reconstructAnchoredProfile (k : ℕ) :
    Continuous (@reconstructAnchoredProfile k) :=
  continuous_pi fun j => (continuous_prefixGapSum k k).sub (continuous_prefixGapSum k j.val)

private theorem sum_range_adjacentGap (t : ℝ) (L : Ensemble) (n : ℕ) :
    (∑ i ∈ Finset.range n, adjacentGap L i t) = L 0 t - L n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, adjacentGap]
    ring

private theorem prefixGapSum_gapObservation (scale t : ℝ) (L : Ensemble) {k m : ℕ}
    (hm : m ≤ k) : prefixGapSum (gapObservation scale t k L) m = scale * (L 0 t - L m t) := by
  rw [← sum_range_adjacentGap t L m, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := (Finset.mem_range.mp hi).trans_le hm
  simp [gapObservation, hik]

theorem reconstructAnchoredProfile_gapObservation (scale t : ℝ) (k : ℕ) (L : Ensemble) :
    reconstructAnchoredProfile (gapObservation scale t k L) = anchoredProfile scale t k L := by
  funext j
  unfold reconstructAnchoredProfile anchoredProfile
  rw [prefixGapSum_gapObservation scale t L le_rfl,
    prefixGapSum_gapObservation scale t L (Nat.le_of_lt_succ j.isLt)]
  ring

/-- Equality of the same-time gap laws gives equality of the
bottom-anchored height laws, including when the two scales differ. -/
theorem map_anchoredProfile_eq_of_gapObservationLaw_eq {μ ν : Measure Ensemble}
    {a b s t : ℝ} {k : ℕ} (h : gapObservationLaw μ a s k = gapObservationLaw ν b t k) :
    μ.map (anchoredProfile a s k) = ν.map (anchoredProfile b t k) := by
  have hm := (continuous_reconstructAnchoredProfile k).measurable
  have h' := congrArg (fun q : Measure (Fin k → ℝ) => q.map (@reconstructAnchoredProfile k)) h
  change (μ.map (gapObservation a s k)).map _ = (ν.map (gapObservation b t k)).map _ at h'
  rw [Measure.map_map hm (measurable_gapObservation a s k),
    Measure.map_map hm (measurable_gapObservation b t k)] at h'
  simpa only [Function.comp_def, reconstructAnchoredProfile_gapObservation] using h'

end

end AggarwalHuang
