module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepGapCrossing
public import HalfSpaceKPZ.Polymer.BrownianPitmanRecordDisintegration

/-! # When the global transformed-gap test can improve the raw record criterion -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A transformed gap preference against the entire later interval
implies a raw record, except when the raw maximum is already frozen
through the terminal time at the preceding checkpoint. -/
theorem pitmanTransformedGap_early_implies_record_or_terminalFrozen
    (d : C(ℝ,ℝ)) {a X b u T : ℝ} (ha : a ≤ X) (hu : u ∈ Ico X b) (hbT : b ≤ T)
    (hGap : let R : C(ℝ,ℝ) := ⟨fun v ↦ 2*pitmanRunningMaximum d a v-d v,
        ((continuous_pitmanRunningMaximum d a).const_mul 2).sub d.continuous⟩
      pitmanRunningMaximum (-R) b T < -R u) :
    pitmanRunningMaximum d a X < pitmanRunningMaximum d a b ∨
      pitmanRunningMaximum d a T = pitmanRunningMaximum d a X := by
  let M := pitmanRunningMaximum d a
  let R : C(ℝ,ℝ) := ⟨fun v ↦ 2*M v-d v,
    ((continuous_pitmanRunningMaximum d a).const_mul 2).sub d.continuous⟩
  have hXu : X ≤ u := hu.1
  have hub : u ≤ b := hu.2.le
  have haU := ha.trans hXu
  have haB := haU.trans hub
  have hXA : M X ≤ M u := pitmanRunningMaximum_mono d ha hXu
  have hUB : M u ≤ M b := pitmanRunningMaximum_mono d haU hub
  have hBT := pitmanRunningMaximum_mono d haB hbT
  change M X < M b ∨ M T = M X
  by_cases hFrozen : M T = M X
  · exact Or.inr hFrozen
  · left
    have hLT : M X < M T := lt_of_le_of_ne (hXA.trans (hUB.trans hBT)) (Ne.symm hFrozen)
    by_contra! hNo
    have hFlat : M u = M X := le_antisymm (hUB.trans hNo) hXA
    have hInv (t : ℝ) (ht : a ≤ t) (htT : t ≤ T) :
        M t = min (M T) (pitmanFutureMinimum R T t) := by
      rw [pitmanFutureMinimum_eq_sInf _ htT]
      exact pitmanRunningMaximum_eq_min_futureGap d ht htT
    have hMu : pitmanFutureMinimum R T u = M X := by
      have h := hInv u haU (hub.trans hbT)
      rw [hFlat] at h
      by_cases hu' : M T ≤ pitmanFutureMinimum R T u
      · rw [min_eq_left hu'] at h
        exact (hLT.ne h).elim
      · rw [min_eq_right (le_of_not_ge hu')] at h
        exact h.symm
    have hu' : pitmanFutureMinimum R T u ≤ R u := by
      rw [pitmanFutureMinimum_eq_sInf _ (hub.trans hbT)]
      exact csInf_le (isCompact_Icc.image R.continuous).bddBelow ⟨u,⟨le_rfl,hub.trans hbT⟩,rfl⟩
    have hb' : -pitmanRunningMaximum (-R) b T ≤ pitmanFutureMinimum R T b := by
      rw [pitmanFutureMinimum_eq_sInf _ hbT]
      apply le_csInf ((nonempty_Icc.mpr hbT).image _)
      rintro _ ⟨v,hv,rfl⟩
      have h := (exists_pitmanRunningMaximum_eq (-R) hbT).2 v hv
      exact neg_le.mp (by simpa only [neg_apply,neg_neg] using h)
    change pitmanRunningMaximum (-R) b T < -R u at hGap
    have hGap' : R u < -pitmanRunningMaximum (-R) b T := by
      simpa only [neg_neg] using neg_lt_neg hGap
    have hV : M X < pitmanFutureMinimum R T b :=
      (hMu ▸ hu').trans_lt (hGap'.trans_le hb')
    exact (hNo.not_gt (hInv b haB hbT ▸ lt_min hLT hV))

/-- At the common proposed cutoff there is at least one raw pair whose
maximum has no further increase through the terminal time. -/
@[expose] def brownianMelonSweepTerminalFrozen (k p : ℕ) (B T : ℝ)
    (w : ℕ → C(ℝ≥0,ℝ)) : Prop :=
  ∃ j < p,
    let g := lineEnsembleTropicalPitmanSequence (brownianMelonDriverLines w) 0
      (lineEnsembleTropicalSweepOrder (k-j) j)
    let r := k-(j+1)
    let d := g (r+1)-g r
    pitmanRunningMaximum d 0 T = pitmanRunningMaximum d 0 B

/-- The global transformed-gap sweep criterion can succeed where the raw
criterion fails only if one pair has frozen by the common cutoff. -/
theorem measure_brownianMelonSweepGapChain_le_recordChain_add_terminalFrozen
    (k p : ℕ) {s B T : ℝ} (hs : 0 ≤ s) (hBT : B ≤ T) :
    brownianMelonDriverLaw {w | ∃ X : ℕ → ℝ, Monotone X ∧ s ≤ X 0 ∧
        X p ≤ B ∧ brownianMelonSweepGapEvidence k p T X w} ≤
      brownianMelonDriverLaw {w | ∃ X : ℕ → ℝ, Monotone X ∧ s ≤ X 0 ∧
        X p ≤ B ∧ brownianMelonSweepRecords k p X w} +
        brownianMelonDriverLaw {w | brownianMelonSweepTerminalFrozen k p B T w} := by
  let E := {w | ∃ X : ℕ → ℝ, Monotone X ∧ s ≤ X 0 ∧
        X p ≤ B ∧ brownianMelonSweepRecords k p X w}
  let F := {w | brownianMelonSweepTerminalFrozen k p B T w}
  refine (measure_mono (t := E ∪ F) ?_).trans (measure_union_le E F)
  rintro w ⟨X,hX,hStart,hEnd,hEvidence⟩
  by_cases hF : w ∈ F
  · exact Or.inr hF
  · left
    refine ⟨X,hX,hStart,hEnd,?_⟩
    intro j hj
    let g := lineEnsembleTropicalPitmanSequence (brownianMelonDriverLines w) 0
      (lineEnsembleTropicalSweepOrder (k-j) j)
    let r := k-(j+1)
    let d := g (r+1)-g r
    let q := lineEnsembleTropicalPitmanPair g r 0
    let D := q (r+1)-q r
    let R : C(ℝ,ℝ) := ⟨fun v ↦ 2*pitmanRunningMaximum d 0 v-d v,
      ((continuous_pitmanRunningMaximum d 0).const_mul 2).sub d.continuous⟩
    have hD : D = -R := by
      ext v
      change q (r+1) v-q r v = -(2*pitmanRunningMaximum d 0 v-d v)
      simp only [q,lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,ite_true,
        Nat.succ_ne_self,ite_false,d,sub_apply]
      ring
    change pitmanRunningMaximum d 0 (X j) < pitmanRunningMaximum d 0 (X (j+1))
    have hJ : 0 ≤ X j := (hs.trans hStart).trans (hX (Nat.zero_le _))
    have hB : X (j+1) ≤ B := (hX (Nat.succ_le_of_lt hj)).trans hEnd
    rcases hEvidence j hj with h | ⟨u,hu,hU⟩
    · exact h
    · change pitmanRunningMaximum D (X (j+1)) T < D u at hU
      rw [hD] at hU
      have hr := pitmanTransformedGap_early_implies_record_or_terminalFrozen d hJ hu
        (hB.trans hBT) (by exact hU)
      rcases hr with h | h
      · exact h
      · exfalso
        apply hF
        refine ⟨j,hj,?_⟩
        change pitmanRunningMaximum d 0 T = pitmanRunningMaximum d 0 B
        have hJB := (hX (Nat.le_succ j)).trans hB
        exact le_antisymm (h.trans_le (pitmanRunningMaximum_mono d hJ hJB))
          (pitmanRunningMaximum_mono d (hJ.trans hJB) hBT)

/-- The raw running maximum in a sweep step is the augmented suffix
last passage value less the incoming line, up to the initial height. -/
theorem pitmanRunningMaximum_lineEnsembleTropicalSweep_eq
    (f : ℕ → C(ℝ,ℝ)) (r j : ℕ) {a t : ℝ} (hat : a ≤ t) :
    let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (r+1) j)
    pitmanRunningMaximum (g (r+1)-g r) a t =
      lineEnsembleLastPassage f r (j+1) a t+f (r+1+j) a-f r t := by
  intro g
  have hOff : g r = f r := lineEnsembleTropicalPitmanSequence_off_above f a _ r
    (fun b hb ↦ (Nat.lt_succ_self r).trans_le
      (mem_lineEnsembleTropicalSweepOrder (r+1) j b hb).1)
  have h := lineEnsembleTropicalSweep_top f r (j+1) hat
  rw [lineEnsembleTropicalSweepOrder,lineEnsembleTropicalPitmanSequence_append] at h
  change lineEnsembleTropicalPitmanPair g r a r t = _ at h
  simp only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,ite_true,
    show r+(j+1)=r+1+j by omega] at h
  rw [← h, hOff]
  ring

/-- A frozen sweep maximum is equivalent to an exact equality of the
augmented suffix and the incoming-line increments. -/
theorem pitmanRunningMaximum_lineEnsembleTropicalSweep_frozen_iff
    (f : ℕ → C(ℝ,ℝ)) (r j : ℕ) {a B T : ℝ} (haB : a ≤ B) (hBT : B ≤ T) :
    let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (r+1) j)
    pitmanRunningMaximum (g (r+1)-g r) a T = pitmanRunningMaximum (g (r+1)-g r) a B ↔
      lineEnsembleLastPassage f r (j+1) a T-lineEnsembleLastPassage f r (j+1) a B =
        f r T-f r B := by
  intro g
  rw [pitmanRunningMaximum_lineEnsembleTropicalSweep_eq f r j (haB.trans hBT),
    pitmanRunningMaximum_lineEnsembleTropicalSweep_eq f r j haB]
  constructor <;> intro h <;> linarith only [h]

end HalfSpaceKPZ.Polymer
