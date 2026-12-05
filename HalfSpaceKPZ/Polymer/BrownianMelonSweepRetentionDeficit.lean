module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepGapFreeze

/-! # Raw retention deficit under the transformed-gap sweep -/

noncomputable section
public section

open Set
open scoped BigOperators NNReal

namespace HalfSpaceKPZ.Polymer

/-- Charge the terminal drawdown at a sweep checkpoint only when the
running maximum has already reached its terminal value. -/
@[expose] def lineEnsembleSweepTerminalRetentionCharge (f : ℕ → C(ℝ,ℝ))
    (k : ℕ) (a T : ℝ) (X : ℕ → ℝ) (j : ℕ) : ℝ :=
  let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (k-j) j)
  let r := k-(j+1)
  let d := g (r+1)-g r
  let M := pitmanRunningMaximum d a
  if M T = M (X j) then M T-d T else 0

/-- A global transformed-gap chain produces a raw path that retains the
initial line through the source, at a deficit bounded by the sum of the
terminal drawdowns at the checkpoints that are already frozen. -/
theorem lineEnsembleLastPassage_retain_start_le_sweepTerminalRetentionCharges
    (f : ℕ → C(ℝ,ℝ)) (k p : ℕ) (hp : p ≤ k)
    {a s T : ℝ} (has : a ≤ s) (X : ℕ → ℝ) (hX : Monotone X) (hStart : s ≤ X 0)
    (hEvidence : ∀ j < p,
      let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (k-j) j)
      let r := k-(j+1)
      let d := g (r+1)-g r
      let q := lineEnsembleTropicalPitmanPair g r a
      let D := q (r+1)-q r
      pitmanRunningMaximum d a (X j) < pitmanRunningMaximum d a (X (j+1)) ∨
        ∃ u ∈ Ico (X j) (X (j+1)), pitmanRunningMaximum D (X (j+1)) T < D u) :
    ∀ {t : ℝ}, X p ≤ t → t ≤ T →
      lineEnsembleLastPassage f (k-p) p a t ≤ (f k s-f k a)+
        lineEnsembleLastPassage f (k-p) p s t+
          ∑ j ∈ Finset.range p, lineEnsembleSweepTerminalRetentionCharge f k a T X j := by
  have hSX (j : ℕ) : s ≤ X j := hStart.trans (hX (Nat.zero_le _))
  induction p with
  | zero =>
    intro t ht _
    have hst := hStart.trans ht
    simp only [Nat.sub_zero,lineEnsembleLastPassage_zero f k (has.trans hst),
      lineEnsembleLastPassage_zero f k hst, Finset.range_zero, Finset.sum_empty,add_zero]
    linarith
  | succ p ih =>
    intro t ht htT
    let r := k-(p+1)
    let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (k-p) p)
    let d := g (r+1)-g r
    let q := lineEnsembleTropicalPitmanPair g r a
    let D := q (r+1)-q r
    let M := pitmanRunningMaximum d a
    let E := lineEnsembleSweepTerminalRetentionCharge f k a T X p
    have hr : r+1 = k-p := by unfold r; omega
    have hst := (hSX _).trans ht
    have hat := has.trans hst
    have haX := has.trans (hSX p)
    have hXB : X p ≤ X (p+1) := hX (Nat.le_succ _)
    have hBT := ht.trans htT
    have hForm (v : ℝ) (hv : a ≤ v) :
        d v = lineEnsembleLastPassage f (r+1) p a v+f k a-f r v := by
      have hUnchanged : g r = f r := by
        apply lineEnsembleTropicalPitmanSequence_off_above
        intro b hb
        have hb₀ := (mem_lineEnsembleTropicalSweepOrder (k-p) p b hb).1
        omega
      have hg : g (r+1) v = lineEnsembleLastPassage f (r+1) p a v+f k a := by
        have h := lineEnsembleTropicalSweep_top f (k-p) p hv
        rw [show k-p+p = k by omega] at h
        change g (k-p) v = _ at h
        rwa [← hr] at h
      change g (r+1) v-g r v = _
      rw [hg,hUnchanged]
    have hCharge : E = if M T = M (X p) then M T-d T else 0 := rfl
    have hPick : ∃ v ∈ Icc (X p) t, M t ≤ d v+E := by
      have hStep := hEvidence p (Nat.lt_succ_self _)
      change M (X p) < M (X (p+1)) ∨
        ∃ u ∈ Ico (X p) (X (p+1)), pitmanRunningMaximum D (X (p+1)) T < D u at hStep
      by_cases hRise : M (X p) < M (X (p+1))
      · obtain ⟨⟨v,hv,hvMax⟩,_⟩ := exists_pitmanRunningMaximum_eq d hat
        have hvX : X p < v := by
          by_contra! hvX
          have hvB := (exists_pitmanRunningMaximum_eq d haX).2 v ⟨hv.1,hvX⟩
          exact hRise.not_ge ((pitmanRunningMaximum_mono d (haX.trans hXB) ht).trans
            (hvMax ▸ hvB))
        have hXT : M (X p) < M T := hRise.trans_le (pitmanRunningMaximum_mono d (haX.trans hXB) hBT)
        refine ⟨v,⟨hvX.le,hv.2⟩,?_⟩
        rw [hCharge,ite_eq_right hXT.ne',add_zero,hvMax]
      · obtain ⟨u,hu,huGap⟩ := hStep.resolve_left hRise
        let R : C(ℝ,ℝ) := ⟨fun v ↦ 2*M v-d v,
          ((continuous_pitmanRunningMaximum d a).const_mul 2).sub d.continuous⟩
        have hD : D = -R := by
          ext v
          change q (r+1) v-q r v = -(2*pitmanRunningMaximum d a v-d v)
          simp only [q,lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,ite_true,
            Nat.succ_ne_self,ite_false,d,sub_apply]
          ring
        rw [hD] at huGap
        have hFrozen := (pitmanTransformedGap_early_implies_record_or_terminalFrozen d haX hu hBT
          huGap).resolve_left hRise
        have hMu : M u = M T := by
          apply le_antisymm (pitmanRunningMaximum_mono d (haX.trans hu.1) (hu.2.le.trans hBT))
          exact hFrozen.trans_le (pitmanRunningMaximum_mono d haX hu.1)
        have hEval := (exists_pitmanRunningMaximum_eq (-R) hBT).2 T ⟨hBT,le_rfl⟩
        have hDiff := hEval.trans_lt huGap
        change -(2*M T-d T) < -(2*M u-d u) at hDiff
        rw [hMu] at hDiff
        refine ⟨u,⟨hu.1,hu.2.le.trans ht⟩,?_⟩
        have hMT := pitmanRunningMaximum_mono d hat htT
        rw [hCharge,ite_eq_left hFrozen]
        linarith only [hMT,hDiff]
    obtain ⟨v,hv,hvMax⟩ := hPick
    obtain ⟨w,hw,hW⟩ := (lineEnsembleLastPassage_lineCut f r 0 p hat).1
    simp only [Nat.zero_add,Nat.add_comm 1 p] at hW
    have hCut (u : ℝ) (hu : u ∈ Icc a t) :
        lineEnsembleLastPassage f (r+1) p a u+lineEnsembleLastPassage f r 0 u t = d u+f r t-f k a := by
      rw [hForm u hu.1,lineEnsembleLastPassage_zero f r hu.2]
      ring
    have hVa : v ∈ Icc a t := ⟨haX.trans hv.1,hv.2⟩
    have hOpt : lineEnsembleLastPassage f r (p+1) a t ≤
        lineEnsembleLastPassage f (r+1) p a v+lineEnsembleLastPassage f r 0 v t+E := by
      rw [hW,hCut w hw,hCut v hVa]
      have hWmax := (exists_pitmanRunningMaximum_eq d hat).2 w hw
      linarith only [hWmax,hvMax]
    have hRetain := ih (by omega) (fun j hj ↦ hEvidence j (hj.trans (Nat.lt_succ_self _)))
      hv.1 (hv.2.trans htT)
    rw [← hr] at hRetain
    have hUpper := (lineEnsembleLastPassage_lineCut f r 0 p hst).2 v
      ⟨(hSX p).trans hv.1,hv.2⟩
    simp only [Nat.zero_add,Nat.add_comm 1 p] at hUpper
    rw [Finset.sum_range_succ]
    change lineEnsembleLastPassage f r (p+1) a t ≤ _+_+(_+E)
    linarith only [hOpt,hRetain,hUpper]

/-- The terminal charge, on a frozen step, is the gap between the top
of the augmented suffix and the top of its predecessor. -/
theorem lineEnsembleSweepTerminalRetentionCharge_eq_suffixTopGap
    (f : ℕ → C(ℝ,ℝ)) {j k : ℕ} (hj : j < k) {a T : ℝ} (haT : a ≤ T)
    (X : ℕ → ℝ) :
    let r := k-(j+1)
    let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (k-j) j)
    let d := g (r+1)-g r
    let M := pitmanRunningMaximum d a
    lineEnsembleSweepTerminalRetentionCharge f k a T X j =
      if M T = M (X j) then
        lineEnsembleLastPassage f r (j+1) a T-lineEnsembleLastPassage f (r+1) j a T
      else 0 := by
  intro r g d M
  have hr : r+1 = k-j := by unfold r; omega
  have hOff : g r = f r := by
    apply lineEnsembleTropicalPitmanSequence_off_above
    intro b hb
    have h := (mem_lineEnsembleTropicalSweepOrder (k-j) j b hb).1
    omega
  have hH : g (r+1) T = lineEnsembleLastPassage f (r+1) j a T+f (r+1+j) a := by
    rw [hr]
    exact lineEnsembleTropicalSweep_top f (k-j) j haT
  have hM : M T = lineEnsembleLastPassage f r (j+1) a T+f (r+1+j) a-f r T := by
    have h := pitmanRunningMaximum_lineEnsembleTropicalSweep_eq f r j haT
    simpa only [M,d,g,hr] using h
  change (if M T = M (X j) then M T-d T else 0) = _
  have h : M T-d T =
      lineEnsembleLastPassage f r (j+1) a T-lineEnsembleLastPassage f (r+1) j a T := by
    rw [hM,show d T = g (r+1) T-g r T from rfl,hH,hOff]
    ring
  rw [h]

/-- A qualifying Brownian sweep has raw start-retention deficit at most
the sum of terminal top-gap charges on the frozen steps. -/
theorem brownianMelonSweepGapEvidence_retain_raw_start_le_terminalRetentionCharges
    (k p : ℕ) (hp : p ≤ k) (w : ℕ → C(ℝ≥0,ℝ)) {s t T : ℝ} (hs : 0 ≤ s)
    (X : ℕ → ℝ) (hX : Monotone X) (hStart : s ≤ X 0) (hEnd : X p ≤ t) (htT : t ≤ T)
    (hEvidence : brownianMelonSweepGapEvidence k p T X w) :
    lineEnsembleLastPassage (brownianMelonDriverLines w) (k-p) p 0 t ≤
      (w k s.toNNReal-w k 0)+lineEnsembleLastPassage (brownianMelonDriverLines w) (k-p) p s t+
        ∑ j ∈ Finset.range p,
          lineEnsembleSweepTerminalRetentionCharge (brownianMelonDriverLines w) k 0 T X j := by
  simpa only [brownianMelonDriverLines,ContinuousMap.coe_mk,Real.toNNReal_zero] using
    (lineEnsembleLastPassage_retain_start_le_sweepTerminalRetentionCharges
      (brownianMelonDriverLines w) k p hp hs X hX hStart hEvidence hEnd htT)

end HalfSpaceKPZ.Polymer
