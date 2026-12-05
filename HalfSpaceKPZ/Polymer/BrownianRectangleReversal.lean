module

public import HalfSpaceKPZ.Polymer.BrownianMelonShiftedRectangle
public import HalfSpaceKPZ.Polymer.LineEnsembleRankTilt

/-! # Time and rank reversal of a Brownian rectangle -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Reverse active ranks and time, changing signs so forward passage
weights are preserved. -/
@[expose] def lineEnsembleReverseRectangle (k : ℕ) (u : ℝ) (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  ⟨fun z ↦ f (k-i) u-f (k-i) (u-z),
    continuous_const.sub ((f (k-i)).continuous.comp (continuous_const.sub continuous_id))⟩

theorem lineEnsemblePathWeight_reverseRectangle (f : ℕ → C(ℝ,ℝ)) (k : ℕ)
    (u : ℝ) (q : Fin (k+2) → ℝ) :
    lineEnsemblePathWeight (lineEnsembleReverseRectangle k u f) 0 k (fun j ↦ u-q j.rev) =
      lineEnsemblePathWeight f 0 k q := by
  unfold lineEnsemblePathWeight
  rw [← Equiv.sum_comp (Fin.revPerm (n := k+1)) (fun j : Fin (k+1) ↦
    f (0+(k-j.val)) (q j.succ) - f (0+(k-j.val)) (q j.castSucc))]
  apply Finset.sum_congr rfl
  intro j _
  have he : k-(k-j.val) = j.val := by omega
  have hj : k-j.rev.val = j.val := by rw [Fin.val_rev]; omega
  simp only [lineEnsembleReverseRectangle, ContinuousMap.coe_mk, zero_add, he,
    Fin.rev_succ, Fin.rev_castSucc, Fin.revPerm_apply, hj]
  rw [sub_sub_cancel,sub_sub_cancel]
  ring

/-- Reversing the rectangle carries the entire feasible clock simplex to
the corresponding reflected endpoints. -/
theorem lineEnsembleLastPassage_reverseRectangle (f : ℕ → C(ℝ,ℝ)) (k : ℕ)
    (u : ℝ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage (lineEnsembleReverseRectangle k u f) 0 k (u-t) (u-s) =
      lineEnsembleLastPassage f 0 k s t := by
  let R (q : Fin (k+2) → ℝ) (j : Fin (k+2)) := u-q j.rev
  have hR {a b : ℝ} {q : Fin (k+2) → ℝ} (hq : q ∈ lineEnsembleJumpTimes k a b) :
      R q ∈ lineEnsembleJumpTimes k (u-b) (u-a) := by
    refine ⟨fun i j hij ↦ sub_le_sub_left (hq.1 (Fin.rev_le_rev.mpr hij)) u, ?_, ?_⟩
    · simp only [R,Fin.rev_zero,hq.2.2]
    · simp only [R,Fin.rev_last,hq.2.1]
  have hRR (q : Fin (k+2) → ℝ) : R (R q) = q := by
    funext i
    simp only [R,Fin.rev_rev,sub_sub_cancel]
  obtain ⟨q,hq,hW,_⟩ := exists_lineEnsembleLastPassage_maximizer f 0 k hst
  obtain ⟨p,hp,hP,_⟩ := exists_lineEnsembleLastPassage_maximizer (lineEnsembleReverseRectangle k u f) 0 k
    (sub_le_sub_left hst u)
  refine le_antisymm ?_ ?_
  · have h := lineEnsemblePathWeight_le_lastPassage f 0 k (hR hp)
    rw [sub_sub_cancel,sub_sub_cancel] at h
    rw [← lineEnsemblePathWeight_reverseRectangle f k u (R p)] at h
    change lineEnsemblePathWeight (lineEnsembleReverseRectangle k u f) 0 k (R (R p)) ≤ _ at h
    rw [hRR,← hP] at h
    exact h
  · have h := lineEnsemblePathWeight_le_lastPassage (lineEnsembleReverseRectangle k u f) 0 k (hR hq)
    rw [lineEnsemblePathWeight_reverseRectangle f k u q,← hW] at h
    exact h

private def reverseInitialRanks (k : ℕ) : ℕ ≃ ℕ where
  toFun i := if i ≤ k then k-i else i
  invFun i := if i ≤ k then k-i else i
  left_inv i := by
    by_cases hi : i ≤ k
    · simp only [ite_eq_left hi,ite_eq_left (by omega : k-i ≤ k)]
      omega
    · simp only [ite_eq_right hi]
  right_inv i := by
    by_cases hi : i ≤ k
    · simp only [ite_eq_left hi,ite_eq_left (by omega : k-i ≤ k)]
      omega
    · simp only [ite_eq_right hi]

private theorem hasLaw_negReversedBrownianPath (u : ℝ≥0) :
    HasLaw (fun p ↦ -reversedBrownianPath u p) brownianPathLaw brownianPathLaw := by
  have m : Measurable (fun p ↦ -reversedBrownianPath u p) :=
    (measurable_reversedBrownianPath u).neg
  have mn : Measurable (fun p : C(ℝ≥0,ℝ) ↦ -p) := measurable_neg
  have hB : HasLaw (fun p : C(ℝ≥0,ℝ) ↦ -p) brownianPathLaw brownianPathLaw :=
    hasLaw_brownianPath_of_isPreBrownianReal _ mn
      isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.neg
  refine ⟨m.aemeasurable,?_⟩
  change brownianPathLaw.map ((fun p : C(ℝ≥0,ℝ) ↦ -p) ∘ reversedBrownianPath u) = _
  rw [← Measure.map_map mn (measurable_reversedBrownianPath u),
    (hasLaw_reversedBrownianPath u).map_eq,hB.map_eq]

/-- Reverse the first `k+1` Brownian lines, reverse the time increments
at `u`, and choose the Brownian extension beyond that time. -/
def reversedBrownianRectangleDrivers (k : ℕ) (u : ℝ≥0)
    (p : ℕ → C(ℝ≥0,ℝ)) (i : ℕ) : C(ℝ≥0,ℝ) :=
  -reversedBrownianPath u (p (reverseInitialRanks k i))

theorem measurable_reversedBrownianRectangleDrivers (k : ℕ) (u : ℝ≥0) :
    Measurable (reversedBrownianRectangleDrivers k u) :=
  Measurable.of_eval fun i ↦ (measurable_reversedBrownianPath u).neg.comp
    (measurable_pi_apply (reverseInitialRanks k i))

theorem map_reversedBrownianRectangleDrivers_eq (k : ℕ) (u : ℝ≥0) :
    brownianMelonDriverLaw.map (reversedBrownianRectangleDrivers k u) = brownianMelonDriverLaw := by
  let Q (p : ℕ → C(ℝ≥0,ℝ)) i := -reversedBrownianPath u (p i)
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ C(ℝ≥0,ℝ)) (reverseInitialRanks k).symm
  have mQ : Measurable Q := Measurable.of_eval fun i ↦
    (measurable_reversedBrownianPath u).neg.comp (measurable_pi_apply i)
  have hE : reversedBrownianRectangleDrivers k u = Q ∘ e := by
    funext p i
    have he : e p i = p (reverseInitialRanks k i) := by
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ C(ℝ≥0,ℝ)) (reverseInitialRanks k).symm p (reverseInitialRanks k i)
      simpa only [Equiv.symm_apply_apply] using h
    simp only [reversedBrownianRectangleDrivers,Function.comp_apply,Q,he]
  have hMap : brownianMelonDriverLaw.map e = brownianMelonDriverLaw :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ brownianPathLaw) _
  rw [hE,← Measure.map_map mQ e.measurable,hMap]
  unfold brownianMelonDriverLaw Q
  rw [Measure.infinitePi_map_pi _ (f := fun _ p ↦ -reversedBrownianPath u p) (fun _ ↦ (measurable_reversedBrownianPath u).neg)]
  congr 1
  funext _
  exact (hasLaw_negReversedBrownianPath u).map_eq

/-- On the reversal interval the reversed Brownian drivers agree with
the deterministic time and rank reflection. -/
theorem brownianMelonDriverLines_reverseRectangle_apply (p : ℕ → C(ℝ≥0,ℝ)) (k : ℕ) (u : ℝ≥0)
    {i : ℕ} (hiv : i ≤ k) {v : ℝ} (hv₀ : 0 ≤ v) (hvu : v ≤ (u:ℝ)) :
    lineEnsembleReverseRectangle k u (brownianMelonDriverLines p) i v =
      brownianMelonDriverLines (reversedBrownianRectangleDrivers k u p) i v := by
  have hv' : v.toNNReal ≤ u := (Real.toNNReal_le_iff_le_coe).mpr hvu
  have he : u-v.toNNReal = ((u:ℝ)-v).toNNReal := by
    rw [NNReal.sub_def,Real.coe_toNNReal _ hv₀]
  simp only [lineEnsembleReverseRectangle,brownianMelonDriverLines,reversedBrownianRectangleDrivers,
    ContinuousMap.coe_mk,Real.toNNReal_coe,reversedBrownianPath,neg_apply,max_eq_left hv',
    reverseInitialRanks,Equiv.coe_fn_mk,ite_eq_left hiv,he]
  ring

/-- The reversed Brownian drivers produce reflected last passage
simultaneously for every source and target in the reversal interval. -/
theorem brownianMelonDriverLastPassage_reverseRectangle
    (p : ℕ → C(ℝ≥0,ℝ)) (k : ℕ) (u : ℝ≥0) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ u) :
    lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k s t =
      lineEnsembleLastPassage
        (brownianMelonDriverLines (reversedBrownianRectangleDrivers k u p)) 0 k ((u:ℝ)-t) ((u:ℝ)-s) := by
  rw [← lineEnsembleLastPassage_reverseRectangle _ _ (u:ℝ) hst]
  apply lineEnsembleLastPassage_congr_active_ranks _ _ _ _ (sub_le_sub_left hst _)
  intro i hi v hv
  exact brownianMelonDriverLines_reverseRectangle_apply p k u (by simpa using hi.2)
    ((sub_nonneg.mpr ht).trans hv.1) (hv.2.trans (sub_le_self _ hs))

end HalfSpaceKPZ.Polymer
