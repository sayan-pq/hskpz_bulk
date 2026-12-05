module

public import HalfSpaceKPZ.Polymer.LineEnsembleDisjointMelonEndpoints
public import HalfSpaceKPZ.Polymer.LineEnsembleDisjointPitman
public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalMelonOrder
public import HalfSpaceKPZ.Polymer.BrownianRectangleReversal

/-! # DOV Lemma 5.3 for continuous line ensembles -/

noncomputable section
public section

open Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- First passage along paths moving from the top rank to rank `k` as
time increases. Reversing a path makes it a descending last-passage
path and negates each line increment. -/
@[expose] def lineEnsembleBackwardFirstPassage (f : ℕ → C(ℝ,ℝ)) (k : ℕ) (s t : ℝ) : ℝ :=
  -lineEnsembleLastPassage (lineEnsembleReflectTime f) 0 k (-t) (-s)

private theorem disjointPathWeight_reverse {d m : ℕ} (f g : ℕ → C(ℝ,ℝ)) (u : ℝ)
    (hRev : ∀ i ≤ d, ∀ v ∈ Icc 0 u, g i v = lineEnsembleReverseRectangle d u f i v)
    {s t : Fin m → ℝ} (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, t i ≤ u)
    {q : Fin m → Fin (d+2) → ℝ} (hq : q ∈ disjointLineEnsembleJumpTimes d s t) :
    disjointLineEnsemblePathWeight g 0 d (fun i j ↦ u-q i.rev j.rev) =
      disjointLineEnsemblePathWeight f 0 d q := by
  unfold disjointLineEnsemblePathWeight
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin m ↦ lineEnsemblePathWeight f 0 d (q i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.revPerm_apply,← lineEnsemblePathWeight_reverseRectangle f d u (q i.rev)]
  have hInterval (j : Fin (d+2)) : u-q i.rev j.rev ∈ Icc 0 u := by
    have hLow := (hs i.rev).trans ((hq.1 i.rev).2.1 ▸ (hq.1 i.rev).1 (Fin.zero_le j.rev))
    have hHigh := ((hq.1 i.rev).1 (Fin.le_last j.rev)).trans ((hq.1 i.rev).2.2 ▸ ht i.rev)
    exact ⟨sub_nonneg.mpr hHigh,sub_le_self _ hLow⟩
  unfold lineEnsemblePathWeight
  apply Finset.sum_congr rfl
  intro j _
  rw [hRev _ (by omega) _ (hInterval j.succ),hRev _ (by omega) _ (hInterval j.castSucc)]

private theorem disjointLastPassage_reverse {d m : ℕ} (f g : ℕ → C(ℝ,ℝ)) (u : ℝ)
    (hRev : ∀ i ≤ d, ∀ v ∈ Icc 0 u, g i v = lineEnsembleReverseRectangle d u f i v)
    {s t : Fin m → ℝ} (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, t i ≤ u)
    (hne : (disjointLineEnsembleJumpTimes d s t).Nonempty) :
    disjointLineEnsembleLastPassage f 0 d s t =
      disjointLineEnsembleLastPassage g 0 d (fun i ↦ u-t i.rev) (fun i ↦ u-s i.rev) := by
  obtain ⟨q,hq,hMax⟩ := exists_disjointLineEnsembleLastPassage_maximizer f 0 d hne
  have hQ := disjointLineEnsembleJumpTimes_reverse hq u
  obtain ⟨p,hp,hMax'⟩ := exists_disjointLineEnsembleLastPassage_maximizer g 0 d ⟨_,hQ⟩
  have hP : (fun i j ↦ u-p i.rev j.rev) ∈ disjointLineEnsembleJumpTimes d s t := by
    simpa only [Fin.rev_rev,sub_sub_cancel] using disjointLineEnsembleJumpTimes_reverse hp u
  apply le_antisymm
  · rw [hMax,← disjointPathWeight_reverse f g u hRev hs ht hq]
    exact disjointLineEnsemblePathWeight_le_lastPassage g 0 d hQ
  · rw [hMax']
    have h := disjointPathWeight_reverse f g u hRev hs ht hP
    simp only [Fin.rev_rev,sub_sub_cancel] at h
    rw [h]
    exact disjointLineEnsemblePathWeight_le_lastPassage f 0 d hP

private theorem staggeredStarts_reverse {k : ℕ} (x u : ℝ) :
    (fun (i : Fin (k+1)) ↦ u-melonStaggeredStarts k x i.rev) = melonStaggeredEnds k (u-x) u := by
  funext i
  have hi := i.isLt
  by_cases h : i = 0
  · subst i
    simp [melonStaggeredStarts,melonStaggeredEnds,Fin.rev_zero]
  · have he : i.rev.val < k := by
      have hPos : 0 < i.val := Nat.pos_of_ne_zero (fun hh ↦ h (Fin.ext hh))
      rw [Fin.val_rev]
      omega
    simp only [melonStaggeredStarts,melonStaggeredEnds,ite_eq_left he,ite_eq_right h,sub_zero]

private theorem passage_same_time (f : ℕ → C(ℝ,ℝ)) (k : ℕ) (s : ℝ) :
    lineEnsembleLastPassage f 0 k s s = 0 := by
  obtain ⟨p,hp,hMax,-⟩ := exists_lineEnsembleLastPassage_maximizer f 0 k (s := s) le_rfl
  have h (j : Fin (k+2)) : p j = s :=
    (hp.2.2 ▸ hp.1 (Fin.le_last j)).antisymm (hp.2.1 ▸ hp.1 (Fin.zero_le j))
  simp only [hMax,lineEnsemblePathWeight,h,sub_self,Finset.sum_const_zero]

/-- DOV equation (16) for the centered triangular melon. Its first
`k+1` curves sum to the corresponding disjoint passage in the raw input. -/
theorem dov_melon_sum_eq_disjointLastPassage (f : ℕ → C(ℝ,ℝ)) {d k : ℕ} (hk : k ≤ d)
    {u : ℝ} (hu : 0 ≤ u) :
    let F : ℕ → C(ℝ,ℝ) := fun i ↦ f i-ContinuousMap.const ℝ (f i 0)
    ∑ i : Fin (k+1), lineEnsembleTropicalMelon F 0 d 0 i.val u =
      disjointLineEnsembleLastPassage f 0 d (fun (_ : Fin (k+1)) ↦ 0) (fun _ ↦ u) := by
  intro F
  let W := lineEnsembleTropicalMelon F 0 d 0
  have hF (i : ℕ) : F i 0 = 0 := by simp [F]
  have hEnds : melonStaggeredEnds k u u = fun _ ↦ u := by funext i; simp [melonStaggeredEnds]
  have hStarts : melonStaggeredStarts k 0 = fun _ ↦ 0 := by funext i; simp [melonStaggeredStarts]
  have hne := disjointLineEnsembleJumpTimes_staggeredStarts_nonempty hk le_rfl hu
  rw [hStarts] at hne
  have hOrdered (v : ℝ) (hv : 0 ≤ v) ⦃i j : ℕ⦄ (hij : i ≤ j) (hj : j ≤ d) : W j v ≤ W i v :=
    lineEnsembleTropicalMelon_ordered F 0 d 0 hF hv (Nat.zero_le _) hij (by simpa using hj)
  have hSum := disjointLineEnsembleLastPassage_staggeredEnds W hk hu le_rfl
    (fun i _ ↦ lineEnsembleTropicalMelon_zero_at_start F 0 d 0 hF i) hOrdered
  rw [hEnds,passage_same_time,add_zero,
    disjointLineEnsembleLastPassage_tropicalMelon F 0 d (fun _ ↦ le_rfl) hne] at hSum
  have hWeight (q : Fin (k+1) → Fin (d+2) → ℝ) :
      disjointLineEnsemblePathWeight F 0 d q = disjointLineEnsemblePathWeight f 0 d q := by
    unfold disjointLineEnsemblePathWeight lineEnsemblePathWeight
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [F]
  rw [← hSum]
  unfold disjointLineEnsembleLastPassage
  simp_rw [hWeight]

/-- DOV Lemma 5.3 with a reverse environment specified only on the
reversal interval. This permits any continuous extension beyond the cut. -/
theorem lineEnsembleTropicalMelon_reversePrefix_of_agree (f g : ℕ → C(ℝ,ℝ)) {d k : ℕ}
    (hk : k ≤ d) {x u : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u)
    (hf : ∀ i, f i 0 = 0) (hg : ∀ i, g i 0 = 0)
    (hRev : ∀ i ≤ d, ∀ v ∈ Icc 0 u, g i v = lineEnsembleReverseRectangle d u f i v) :
    let W := lineEnsembleTropicalMelon f 0 d 0
    let Wrev := lineEnsembleTropicalMelon g 0 d 0
    lineEnsembleLastPassage W k (d-k) x u - W k u =
      lineEnsembleLastPassage (lineEnsembleReflectTime Wrev) 0 k (-u) (-(u-x)) := by
  let W := lineEnsembleTropicalMelon f 0 d 0
  let Wrev := lineEnsembleTropicalMelon g 0 d 0
  have hu := hx.trans hxu
  have hW₀ (i : ℕ) : W i 0 = 0 := lineEnsembleTropicalMelon_zero_at_start f 0 d 0 hf i
  have hR₀ (i : ℕ) : Wrev i 0 = 0 := lineEnsembleTropicalMelon_zero_at_start g 0 d 0 hg i
  have hOrd (v : ℝ) (hv : 0 ≤ v) ⦃i j : ℕ⦄ (hij : i ≤ j) (hj : j ≤ d) : W j v ≤ W i v :=
    lineEnsembleTropicalMelon_ordered f 0 d 0 hf hv (Nat.zero_le _) hij (by simpa using hj)
  have hRevOrd (v : ℝ) (hv : 0 ≤ v) ⦃i j : ℕ⦄ (hij : i ≤ j) (hj : j ≤ d) : Wrev j v ≤ Wrev i v :=
    lineEnsembleTropicalMelon_ordered g 0 d 0 hg hv (Nat.zero_le _) hij (by simpa using hj)
  have hBundles (a : ℝ) (ha : 0 ≤ a) (hau : a ≤ u) :
      disjointLineEnsembleLastPassage W 0 d (melonStaggeredStarts k a) (fun _ ↦ u) =
        disjointLineEnsembleLastPassage Wrev 0 d (fun _ ↦ 0) (melonStaggeredEnds k (u-a) u) := by
    have hS (i : Fin (k+1)) : 0 ≤ melonStaggeredStarts k a i := by
      unfold melonStaggeredStarts
      split <;> first | exact le_rfl | exact ha
    have hne := disjointLineEnsembleJumpTimes_staggeredStarts_nonempty hk ha hau
    have hne' : (disjointLineEnsembleJumpTimes d (fun _ ↦ 0) (melonStaggeredEnds k (u-a) u)).Nonempty := by
      obtain ⟨q,hq⟩ := hne
      exact ⟨_,by simpa only [sub_self,staggeredStarts_reverse] using disjointLineEnsembleJumpTimes_reverse hq u⟩
    rw [disjointLineEnsembleLastPassage_tropicalMelon f 0 d hS hne,
      disjointLineEnsembleLastPassage_tropicalMelon g 0 d (fun _ ↦ le_rfl) hne']
    simpa only [sub_self,staggeredStarts_reverse] using disjointLastPassage_reverse f g u hRev hS (fun _ ↦ le_rfl) hne
  have hSums : (∑ i : Fin (k+1), W i.val u) = ∑ i : Fin (k+1), Wrev i.val u := by
    have h := hBundles 0 le_rfl hu
    have hStarts : melonStaggeredStarts k 0 = fun _ ↦ 0 := by funext i; simp [melonStaggeredStarts]
    have hEnds : melonStaggeredEnds k u u = fun _ ↦ u := by funext i; simp [melonStaggeredEnds]
    rw [sub_zero,hStarts,← hEnds,
      disjointLineEnsembleLastPassage_staggeredEnds W hk hu le_rfl (fun i _ ↦ hW₀ i) hOrd,
      disjointLineEnsembleLastPassage_staggeredEnds Wrev hk hu le_rfl (fun i _ ↦ hR₀ i) hRevOrd,
      passage_same_time,passage_same_time,add_zero,add_zero] at h
    exact h
  have h := hBundles x hx hxu
  rw [disjointLineEnsembleLastPassage_staggeredStarts W hk hx hxu (fun i _ ↦ hW₀ i) hOrd,
    disjointLineEnsembleLastPassage_staggeredEnds Wrev hk (sub_nonneg.mpr hxu) (sub_le_self _ hx)
      (fun i _ ↦ hR₀ i) hRevOrd,← hSums,
    Fin.sum_univ_castSucc (fun i : Fin (k+1) ↦ W i.val u)] at h
  change lineEnsembleLastPassage W k (d-k) x u - W k u = _
  simp only [Fin.val_castSucc,Fin.val_last] at h
  linarith

/-- DOV Lemma 5.3 for arbitrary continuous input. As in the paper, the
forward and reversed inputs are centered at their respective opening times. -/
theorem dov_lemma_5_3 (f : ℕ → C(ℝ,ℝ)) {d k : ℕ} (hk : k ≤ d) {x u : ℝ}
    (hx : 0 ≤ x) (hxu : x ≤ u) :
    let F : ℕ → C(ℝ,ℝ) := fun i ↦ f i-ContinuousMap.const ℝ (f i 0)
    let W := lineEnsembleTropicalMelon F 0 d 0
    let Wrev := lineEnsembleTropicalMelon (lineEnsembleReverseRectangle d u f) 0 d 0
    lineEnsembleLastPassage W k (d-k) x u =
      W k u - lineEnsembleBackwardFirstPassage Wrev k (u-x) u := by
  intro F W Wrev
  have h := lineEnsembleTropicalMelon_reversePrefix_of_agree F (lineEnsembleReverseRectangle d u f) hk hx hxu
    (by intro i; simp [F]) (by intro i; simp [lineEnsembleReverseRectangle])
    (by intro i hi v hv; simp [lineEnsembleReverseRectangle,F])
  change lineEnsembleLastPassage W k (d-k) x u - W k u =
    lineEnsembleLastPassage (lineEnsembleReflectTime Wrev) 0 k (-u) (-(u-x)) at h
  rw [lineEnsembleBackwardFirstPassage]
  linarith only [h]

end HalfSpaceKPZ.Polymer
