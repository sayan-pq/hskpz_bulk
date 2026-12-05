module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepChargeSum
public import HalfSpaceKPZ.Polymer.BrownianMelonSweepRetentionDeficit
import HalfSpaceKPZ.Polymer.BrownianMelonSweepRecordObstruction

/-! # Comparing adaptive sweep charges with fixed-cut charges -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The top gap of the shifted suffix is the difference of its two raw
last-passage values with a common bottom driver and time interval. -/
theorem brownianMelonDriverDeletionGap_shiftRank_eq_lastPassage
    (j r : ℕ) (t : ℝ≥0) (p : ℕ → C(ℝ≥0,ℝ)) :
    brownianMelonDriverDeletionGap j t (Fin.last j) (fun i ↦ p (r+i)) =
      lineEnsembleLastPassage (brownianMelonDriverLines p) r (j+1) 0 (t:ℝ)-
        lineEnsembleLastPassage (brownianMelonDriverLines p) (r+1) j 0 (t:ℝ) := by
  let f := brownianMelonDriverLines p
  let f₀ (i : ℕ) := f (r+i)
  let f₁ (i : ℕ) := f (r+1+i)
  simp only [brownianMelonDriverDeletionGap,brownianMelonDriverCompactVisible,
    tropicalBrownianVisibleTerminalRow,ContinuousMap.coe_mk,Fin.succ_last,Fin.rev_last,Fin.val_zero]
  have hShift (i : ℕ) : brownianMelonDriverLines (fun i ↦ p (r+i)) (i+1) = f₁ i := by
    ext u
    change p (r+(i+1)) u.toNNReal = p (r+1+i) u.toNNReal
    rw [show r+(i+1) = r+1+i by omega]
  simp only [hShift]
  change lineEnsembleTropicalMelon f₀ 0 (j+1) 0 0 (t:ℝ)-lineEnsembleTropicalMelon f₁ 0 j 0 0 (t:ℝ) = _
  rw [lineEnsembleTropicalMelon_top f₀ 0 (j+1) t.coe_nonneg,
    lineEnsembleTropicalMelon_top f₁ 0 j t.coe_nonneg]
  simp only [Nat.zero_add]
  rw [lineEnsembleLastPassage_reindex_rank f r (j+1) t.coe_nonneg,
    lineEnsembleLastPassage_reindex_rank f (r+1) j t.coe_nonneg]
  change lineEnsembleLastPassage f₀ 0 (j+1) 0 (t:ℝ)+f (r+(j+1)) 0-
    (lineEnsembleLastPassage f₁ 0 j 0 (t:ℝ)+f (r+1+j) 0) = _
  rw [show r+(j+1) = r+1+j by omega,add_sub_add_right_eq_sub]

/-- A charge frozen at an adaptive checkpoint is bounded by the charge
at any later common cutoff, on the corresponding terminal diameter cap. -/
theorem ofReal_lineEnsembleSweepTerminalRetentionCharge_le_cappedFrozenSuffixCharge
    {k j : ℕ} (hj : j < k) {s t : ℝ≥0} (hst : s ≤ t)
    (L : ℝ) (X : ℕ → ℝ) (hX : 0 ≤ X j) (hXs : X j ≤ (s:ℝ))
    (p : ℕ → C(ℝ≥0,ℝ))
    (hDiameter : brownianMelonDriverTerminalDiameter j t (fun i ↦ p ((k-(j+1))+i)) ≤
      L*√(((j:ℝ)+2)*(t:ℝ))) :
    ENNReal.ofReal (lineEnsembleSweepTerminalRetentionCharge (brownianMelonDriverLines p) k 0 t X j) ≤
      brownianMelonDriverCappedFrozenSuffixCharge k j s t L p := by
  let f := brownianMelonDriverLines p
  let r := k-(j+1)
  let v (i : ℕ) := p (r+i)
  let g := lineEnsembleTropicalPitmanSequence f 0 (lineEnsembleTropicalSweepOrder (k-j) j)
  let d := g (r+1)-g r
  let M := pitmanRunningMaximum d 0
  let D := L*√(((j:ℝ)+2)*(t:ℝ))
  have hst' : (s:ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have hR : r+1 = k-j := by unfold r; omega
  have hC := lineEnsembleSweepTerminalRetentionCharge_eq_suffixTopGap f hj t.coe_nonneg X
  change _ = (if M t = M (X j) then
    lineEnsembleLastPassage f r (j+1) 0 t-lineEnsembleLastPassage f (r+1) j 0 t else 0) at hC
  rw [hC]
  by_cases hFrozen : M t = M (X j)
  · rw [ite_eq_left hFrozen]
    have hMS : M t = M s := le_antisymm (hFrozen.trans_le (pitmanRunningMaximum_mono d hX hXs))
      (pitmanRunningMaximum_mono d s.coe_nonneg hst')
    have hNative := pitmanRunningMaximum_lineEnsembleTropicalSweep_frozen_iff f r j s.coe_nonneg hst'
    rw [hR] at hNative
    have hInc := hNative.mp (by simpa only [M,d,g,hR] using hMS)
    have hShift (u : ℝ≥0) : lineEnsembleLastPassage f r (j+1) 0 (u:ℝ) =
        lineEnsembleLastPassage (brownianMelonDriverLines v) 0 (j+1) 0 (u:ℝ) :=
      lineEnsembleLastPassage_reindex_rank f r (j+1) u.coe_nonneg
    have hShift' (u : ℝ≥0) : f r (u:ℝ) = brownianMelonDriverLines v 0 (u:ℝ) := by
      simp only [f,v,brownianMelonDriverLines,ContinuousMap.coe_mk,Nat.add_zero]
    rw [hShift t,hShift s,hShift' t,hShift' s] at hInc
    have hv := (pitmanRunningMaximum_lineEnsembleTropicalSweep_frozen_iff
      (brownianMelonDriverLines v) 0 j s.coe_nonneg hst').mpr hInc
    have hm : v ∈ brownianMelonDriverCappedFrozen j s t D := ⟨hDiameter,hv⟩
    change _ ≤ (brownianMelonDriverCappedFrozen j s t D).indicator
      (fun q ↦ ENNReal.ofReal (brownianMelonDriverDeletionGap j t (Fin.last j) q)) v
    rw [indicator_of_mem hm,brownianMelonDriverDeletionGap_shiftRank_eq_lastPassage]
  · rw [ite_eq_right hFrozen,ENNReal.ofReal_zero]
    exact zero_le

/-- A successful global sweep with all large suffixes inside their
diameter caps must pay its raw retention deficit through the small-suffix
frontier and the sum of the fixed-cut charges. -/
theorem brownianMelonSweepGapEvidence_retentionDeficit_le_frontier_add_charges
    {k p q : ℕ} (hp : p ≤ k) (hq : q ≤ p) (hq₀ : 0 < q)
    {s t : ℝ≥0} (hst : s ≤ t) (L : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (w : ℕ → C(ℝ≥0,ℝ)) (X : ℕ → ℝ) (hX : Monotone X) (hStart : u ≤ X 0) (hEnd : X p ≤ (s:ℝ))
    (hEvidence : brownianMelonSweepGapEvidence k p t X w)
    (hCap : ∀ j < p, q ≤ j → brownianMelonDriverTerminalDiameter j t
      (fun i ↦ w ((k-(j+1))+i)) ≤ L*√(((j:ℝ)+2)*(t:ℝ))) :
    let f := brownianMelonDriverLines w
    lineEnsembleLastPassage f (k-p) p 0 t-
        ((w k u.toNNReal-w k 0)+lineEnsembleLastPassage f (k-p) p u t) ≤
      lineEnsembleLastPassage f (k-q) q 0 t-lineEnsembleLastPassage f k 0 0 t+
        ∑ j ∈ Finset.range p, (brownianMelonDriverCappedFrozenSuffixCharge k (j+1) s t L w).toReal := by
  intro f
  let H (j : ℕ) := lineEnsembleLastPassage f (k-j) j 0 (t:ℝ)
  let Q (j : ℕ) := lineEnsembleSweepTerminalRetentionCharge f k 0 t X j
  let C (j : ℕ) := brownianMelonDriverCappedFrozenSuffixCharge k j s t L w
  have hRetain := brownianMelonSweepGapEvidence_retain_raw_start_le_terminalRetentionCharges
    k p hp w hu X hX hStart (hEnd.trans (NNReal.coe_le_coe.mpr hst)) le_rfl hEvidence
  have hDef : H p-((w k u.toNNReal-w k 0)+lineEnsembleLastPassage f (k-p) p u t) ≤
      ∑ j ∈ Finset.range p, Q j := by linarith only [hRetain]
  have hG (j : ℕ) (hj : j < p) : 0 ≤ H (j+1)-H j := by
    let r := k-(j+1)
    have hr : r+1 = k-j := by unfold r; omega
    have h := (lineEnsembleLastPassage_lineCut f r 0 j t.coe_nonneg).2 (t:ℝ) ⟨t.coe_nonneg,le_rfl⟩
    simp only [Nat.zero_add,Nat.add_comm 1 j,lineEnsembleLastPassage_zero f r le_rfl,sub_self,add_zero] at h
    change 0 ≤ lineEnsembleLastPassage f r (j+1) 0 t-lineEnsembleLastPassage f (k-j) j 0 t
    rw [← hr]
    exact sub_nonneg.mpr h
  have hQ (j : ℕ) (hj : j < p) : 0 ≤ Q j ∧ Q j ≤ H (j+1)-H j := by
    have h := lineEnsembleSweepTerminalRetentionCharge_eq_suffixTopGap f (hj.trans_le hp) t.coe_nonneg X
    dsimp only at h
    have hr : k-(j+1)+1 = k-j := by omega
    rw [hr] at h
    change Q j = if _ then H (j+1)-H j else 0 at h
    rw [h]
    split
    · exact ⟨hG j hj,le_rfl⟩
    · exact ⟨le_rfl,hG j hj⟩
  have hCfinite (j : ℕ) : C j ≠ ∞ := by
    unfold C brownianMelonDriverCappedFrozenSuffixCharge
    by_cases hmem : (fun i ↦ w ((k-(j+1))+i)) ∈
        brownianMelonDriverCappedFrozen j s t (L*√(((j:ℝ)+2)*(t:ℝ)))
    · rw [indicator_of_mem hmem]
      exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hmem]
      exact ENNReal.zero_ne_top
  have hCHigh (j : ℕ) (hj : j < p) (hjq : q ≤ j) : Q j ≤ (C j).toReal := by
    have hXj : 0 ≤ X j := (hu.trans hStart).trans (hX (Nat.zero_le _))
    have hXjs : X j ≤ (s:ℝ) := (hX hj.le).trans hEnd
    have h := ofReal_lineEnsembleSweepTerminalRetentionCharge_le_cappedFrozenSuffixCharge
      (hj.trans_le hp) hst L X hXj hXjs w (hCap j hj hjq)
    change ENNReal.ofReal (Q j) ≤ C j at h
    exact (ENNReal.toReal_ofReal (hQ j hj).1).symm.trans_le (ENNReal.toReal_mono (hCfinite j) h)
  let U (j : ℕ) := if j < q then H (j+1)-H j else 0
  let V (j : ℕ) := if j = 0 then 0 else (C j).toReal
  have hStep (j : ℕ) (hj : j ∈ Finset.range p) : Q j ≤ U j+V j := by
    have hj' := Finset.mem_range.mp hj
    by_cases hjq : j < q
    · have hV : 0 ≤ V j := by unfold V; split <;> positivity
      rw [show U j = H (j+1)-H j by unfold U; rw [ite_eq_left hjq]]
      exact (hQ j hj').2.trans (le_add_of_nonneg_right hV)
    · have hjn : j ≠ 0 := by omega
      simp only [U,V,ite_eq_right hjq,ite_eq_right hjn,zero_add]
      exact hCHigh j hj' (le_of_not_gt hjq)
  have hU : (∑ j ∈ Finset.range p, U j) = H q-H 0 := by
    unfold U
    rw [← Finset.sum_filter]
    have hFilt : (Finset.range p).filter (fun j ↦ j < q) = Finset.range q := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [hFilt]
    have hTel (l : ℕ) : (∑ j ∈ Finset.range l, (H (j+1)-H j)) = H l-H 0 := by
      induction l with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ,ih]; ring
    exact hTel q
  have hV : (∑ j ∈ Finset.range p, V j) ≤ ∑ j ∈ Finset.range p, (C (j+1)).toReal := by
    have hVnn (j : ℕ) : 0 ≤ V j := by unfold V; split <;> positivity
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ p))
      (fun j _ _ ↦ hVnn j)).trans_eq ?_
    rw [Finset.sum_range_succ']
    simp only [V,Nat.succ_ne_zero,ite_false,ite_true,add_zero]
  have hSum : (∑ j ∈ Finset.range p, Q j) ≤ (H q-H 0)+∑ j ∈ Finset.range p, (C (j+1)).toReal := by
    calc
      _ ≤ ∑ j ∈ Finset.range p, (U j+V j) := Finset.sum_le_sum hStep
      _ = _ + ∑ j ∈ Finset.range p, V j := by rw [Finset.sum_add_distrib,hU]
      _ ≤ _ := by gcongr
  simpa only [H,C,Nat.sub_zero] using hDef.trans hSum

end HalfSpaceKPZ.Polymer
