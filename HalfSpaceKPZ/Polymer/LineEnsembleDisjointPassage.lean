module

public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalMelon
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Disjoint last passage in jump coordinates -/

noncomputable section
public section

open Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

/-- For nondecreasing start and end lists, adjacent paths are strictly
ordered by rank on their common open time interval. In jump coordinates
this says that the earlier path leaves each line no later than the later
path enters it. Zero-duration occupations and repeated endpoints are allowed. -/
@[expose] def disjointLineEnsembleJumpTimes {m : ℕ} (d : ℕ) (s t : Fin m → ℝ) :
    Set (Fin m → Fin (d+2) → ℝ) :=
  {q | (∀ i, q i ∈ lineEnsembleJumpTimes d (s i) (t i)) ∧
    ∀ (i j : Fin m), i.val+1 = j.val → ∀ r : Fin (d+1), q i r.succ ≤ q j r.castSucc}

theorem isCompact_disjointLineEnsembleJumpTimes {m : ℕ} (d : ℕ) (s t : Fin m → ℝ) :
    IsCompact (disjointLineEnsembleJumpTimes d s t) := by
  let E := Set.univ.pi (fun i : Fin m ↦ lineEnsembleJumpTimes d (s i) (t i))
  let I := {p : Fin m × Fin m // p.1.val+1 = p.2.val}
  let F (p : I) (r : Fin (d+1)) : Set (Fin m → Fin (d+2) → ℝ) :=
    {q | q p.val.1 r.succ ≤ q p.val.2 r.castSucc}
  have hF (p : I) (r : Fin (d+1)) : IsClosed (F p r) :=
    isClosed_le ((continuous_apply _).comp (continuous_apply _))
      ((continuous_apply _).comp (continuous_apply _))
  have hEq : disjointLineEnsembleJumpTimes d s t = E ∩ ⋂ p : I, ⋂ r, F p r := by
    ext q
    simp only [disjointLineEnsembleJumpTimes,E,F,mem_ofPred_eq,mem_inter_iff,mem_pi,mem_univ,
      true_implies,mem_iInter]
    exact and_congr_right fun _ ↦ ⟨fun h p r ↦ h _ _ p.property r,fun h i j hij r ↦ h ⟨(i,j),hij⟩ r⟩
  rw [hEq]
  exact (isCompact_univ_pi fun i ↦ isCompact_lineEnsembleJumpTimes d (s i) (t i)).inter_right
    (isClosed_iInter fun p ↦ isClosed_iInter fun r ↦ hF p r)

/-- The sum of the individual path weights. -/
@[expose] def disjointLineEnsemblePathWeight {m : ℕ} (f : ℕ → C(ℝ,ℝ)) (base d : ℕ)
    (q : Fin m → Fin (d+2) → ℝ) : ℝ :=
  ∑ i, lineEnsemblePathWeight f base d (q i)

theorem continuous_disjointLineEnsemblePathWeight {m : ℕ} (f : ℕ → C(ℝ,ℝ)) (base d : ℕ) :
    Continuous (disjointLineEnsemblePathWeight (m := m) f base d) :=
  continuous_finsetSum _ fun i _ ↦
    (continuous_lineEnsemblePathWeight base d).comp (continuous_const.prodMk (continuous_apply i))

/-- Maximum last passage over disjoint paths with the given endpoints. -/
@[expose] def disjointLineEnsembleLastPassage {m : ℕ} (f : ℕ → C(ℝ,ℝ)) (base d : ℕ)
    (s t : Fin m → ℝ) : ℝ :=
  sSup (disjointLineEnsemblePathWeight f base d '' disjointLineEnsembleJumpTimes d s t)

theorem disjointLineEnsemblePathWeight_le_lastPassage {m : ℕ} (f : ℕ → C(ℝ,ℝ)) (base d : ℕ)
    {s t : Fin m → ℝ} {q : Fin m → Fin (d+2) → ℝ} (hq : q ∈ disjointLineEnsembleJumpTimes d s t) :
    disjointLineEnsemblePathWeight f base d q ≤ disjointLineEnsembleLastPassage f base d s t :=
  le_csSup ((isCompact_disjointLineEnsembleJumpTimes d s t).image
    (continuous_disjointLineEnsemblePathWeight f base d)).bddAbove (mem_image_of_mem _ hq)

theorem exists_disjointLineEnsembleLastPassage_maximizer {m : ℕ} (f : ℕ → C(ℝ,ℝ)) (base d : ℕ)
    {s t : Fin m → ℝ} (hne : (disjointLineEnsembleJumpTimes d s t).Nonempty) :
    ∃ q ∈ disjointLineEnsembleJumpTimes d s t,
      disjointLineEnsembleLastPassage f base d s t = disjointLineEnsemblePathWeight f base d q := by
  obtain ⟨q,hq,he,-⟩ := (isCompact_disjointLineEnsembleJumpTimes d s t).exists_sSup_image_eq_and_ge
    hne (continuous_disjointLineEnsemblePathWeight f base d).continuousOn
  exact ⟨q,hq,he⟩

/-- The reversal of time and of the path order matches the order of ranks
in the time-and-rank reversed environment. -/
theorem disjointLineEnsembleJumpTimes_reverse {m d : ℕ} {s t : Fin m → ℝ}
    {q : Fin m → Fin (d+2) → ℝ} (hq : q ∈ disjointLineEnsembleJumpTimes d s t) (u : ℝ) :
    (fun (i : Fin m) (j : Fin (d+2)) ↦ u-q i.rev j.rev) ∈ disjointLineEnsembleJumpTimes d
      (fun i ↦ u-t i.rev) (fun i ↦ u-s i.rev) := by
  refine ⟨fun i ↦ ?_,fun i j hij r ↦ ?_⟩
  · have hi := hq.1 i.rev
    refine ⟨fun a b hab ↦ sub_le_sub_left (hi.1 (Fin.rev_le_rev.mpr hab)) _,?_,?_⟩
    · simp only [Fin.rev_zero,hi.2.2]
    · simp only [Fin.rev_last,hi.2.1]
  · have hji : j.rev.val+1 = i.rev.val := by
      have hj := j.isLt
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    simpa only [Fin.rev_succ,Fin.rev_castSucc] using sub_le_sub_left (hq.2 j.rev i.rev hji r.rev) u

/-- The path weight is its endpoint increment minus the gaps at its
jump times. This lets an ordered ensemble move jumps to a time where
all lines coincide without paying a gap cost. -/
theorem lineEnsemblePathWeight_eq_endpoints_add_jumpGaps (f : ℕ → C(ℝ,ℝ)) (base d : ℕ)
    (q : Fin (d+2) → ℝ) :
    lineEnsemblePathWeight f base d q = f base (q (Fin.last (d+1))) - f (base+d) (q 0) +
      ∑ j : Fin d, (f (base+(d-j.val)) (q j.castSucc.succ) -
        f (base+(d-(j.val+1))) (q j.castSucc.succ)) := by
  unfold lineEnsemblePathWeight
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc (fun j : Fin (d+1) ↦
      f (base+(d-j.val)) (q j.succ)),
    Fin.sum_univ_succ (fun j : Fin (d+1) ↦ f (base+(d-j.val)) (q j.castSucc))]
  simp only [Fin.val_castSucc,Fin.val_succ,Fin.val_last,Fin.val_zero,Fin.succ_last,
    Fin.castSucc_zero,Nat.sub_zero,Nat.sub_self,Nat.add_zero,Fin.castSucc_succ,Finset.sum_sub_distrib]
  ring

private def flattenInitialClocks {m d : ℕ} (p : ℕ) (q : Fin m → Fin (d+2) → ℝ)
    (i : Fin m) (r : Fin (d+2)) : ℝ :=
  if i.val < p ∧ r.val < d+1-i.val then 0 else q i r

private theorem flattenInitialClocks_mem {m d : ℕ} (p : ℕ) (hm : m ≤ d+1) {s t : Fin m → ℝ}
    {q : Fin m → Fin (d+2) → ℝ} (hq : q ∈ disjointLineEnsembleJumpTimes d s t)
    (hs : ∀ i, 0 ≤ s i) (hp : ∀ i, i.val < p → s i = 0) :
    flattenInitialClocks p q ∈ disjointLineEnsembleJumpTimes d s t := by
  have hNonneg (i : Fin m) (r : Fin (d+2)) : 0 ≤ q i r :=
    (hs i).trans ((hq.1 i).2.1 ▸ (hq.1 i).1 (Fin.zero_le _))
  refine ⟨fun i ↦ ?_,fun i j hij r ↦ ?_⟩
  · have hi := i.isLt
    refine ⟨fun r r' hrr ↦ ?_,?_,?_⟩
    · unfold flattenInitialClocks
      split
      · split
        · exact le_rfl
        · exact hNonneg _ _
      · rename_i h
        rw [ite_eq_right (fun h' ↦ h ⟨h'.1,(show r.val ≤ r'.val from hrr).trans_lt h'.2⟩)]
        exact (hq.1 i).1 hrr
    · by_cases hiP : i.val < p
      · rw [flattenInitialClocks,ite_eq_left ⟨hiP,by change 0 < d+1-i.val; omega⟩,hp i hiP]
      · rw [flattenInitialClocks,ite_eq_right (fun h ↦ hiP h.1),(hq.1 i).2.1]
    · rw [flattenInitialClocks,ite_eq_right (fun h ↦ by have h' := h.2; simp only [Fin.val_last] at h'; omega),
        (hq.1 i).2.2]
  · unfold flattenInitialClocks
    split
    · split
      · exact le_rfl
      · exact hNonneg _ _
    · rename_i h
      rw [ite_eq_right (fun h' ↦ h ⟨by omega,by
        have h₀ := h'.2
        simp only [Fin.val_castSucc] at h₀
        simp only [Fin.val_succ]
        omega⟩)]
      exact hq.2 i j hij r

private theorem flattenInitialClocks_weight_le {m d : ℕ} (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (hm : m ≤ d+1)
    {s t : Fin m → ℝ} {q : Fin m → Fin (d+2) → ℝ} (hq : q ∈ disjointLineEnsembleJumpTimes d s t)
    (hs : ∀ i, 0 ≤ s i) (hp : ∀ i, i.val < p → s i = 0)
    (hf0 : ∀ j ≤ d, f j 0 = 0) (hOrd : ∀ (u : ℝ), 0 ≤ u → ∀ ⦃i j⦄, i ≤ j → j ≤ d → f j u ≤ f i u) :
    disjointLineEnsemblePathWeight f 0 d q ≤
      disjointLineEnsemblePathWeight f 0 d (flattenInitialClocks p q) := by
  have hFlat := flattenInitialClocks_mem p hm hq hs hp
  unfold disjointLineEnsemblePathWeight
  apply Finset.sum_le_sum
  intro i _
  rw [lineEnsemblePathWeight_eq_endpoints_add_jumpGaps,lineEnsemblePathWeight_eq_endpoints_add_jumpGaps,
    (hq.1 i).2.1,(hq.1 i).2.2,(hFlat.1 i).2.1,(hFlat.1 i).2.2]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  simp only [Nat.zero_add,flattenInitialClocks]
  split
  · rw [hf0 _ (by omega),hf0 _ (by omega),sub_self]
    exact sub_nonpos.mpr (hOrd _ ((hs i).trans ((hq.1 i).2.1 ▸ (hq.1 i).1 (Fin.zero_le _))) (by omega) (by omega))
  · exact le_rfl

/-- For ordered lines starting together, each path with zero start can
be moved immediately to its own rank, leaving every terminal endpoint
and the other paths unchanged. The replacement is still disjoint and
cannot decrease its weight. -/
theorem exists_disjointLineEnsembleJumpTimes_flatten_initial {m d : ℕ} (f : ℕ → C(ℝ,ℝ))
    (p : ℕ) (hm : m ≤ d+1) {s t : Fin m → ℝ} {q : Fin m → Fin (d+2) → ℝ}
    (hq : q ∈ disjointLineEnsembleJumpTimes d s t) (hs : ∀ i, 0 ≤ s i) (hp : ∀ i, i.val < p → s i = 0)
    (hf0 : ∀ j ≤ d, f j 0 = 0) (hOrd : ∀ (u : ℝ), 0 ≤ u → ∀ ⦃i j⦄, i ≤ j → j ≤ d → f j u ≤ f i u) :
    ∃ Q ∈ disjointLineEnsembleJumpTimes d s t,
      disjointLineEnsemblePathWeight f 0 d q ≤ disjointLineEnsemblePathWeight f 0 d Q ∧
        ∀ i r, Q i r = if i.val < p ∧ r.val < d+1-i.val then 0 else q i r :=
  ⟨_,flattenInitialClocks_mem p hm hq hs hp,flattenInitialClocks_weight_le f p hm hq hs hp hf0 hOrd,fun _ _ ↦ rfl⟩

/-- An endpoint of an earlier path bounds the later path's exit clock on
the line one rank lower for each step in the path index. -/
theorem disjointLineEnsembleJumpTimes_terminal_le_of_le {m d : ℕ} {s t : Fin m → ℝ}
    {q : Fin m → Fin (d+2) → ℝ} (hq : q ∈ disjointLineEnsembleJumpTimes d s t)
    (i j : Fin m) (hij : i ≤ j) (hRank : j.val-i.val ≤ d+1) :
    t i ≤ q j ⟨d+1-(j.val-i.val),by omega⟩ := by
  let P (k : ℕ) := ∀ hj : i.val+k < m, k ≤ d+1 → t i ≤ q ⟨i.val+k,hj⟩ ⟨d+1-k,by omega⟩
  have hP (k : ℕ) : P k := by
    induction k with
    | zero =>
      intro hi _
      change t i ≤ q ⟨i.val+0,hi⟩ ⟨d+1-0,by omega⟩
      simpa only [Nat.add_zero,Nat.sub_zero,Fin.eta,Fin.last] using (hq.1 i).2.2.ge
    | succ k ih =>
      intro hj hk
      let r : Fin (d+1) := ⟨d+1-(k+1),by omega⟩
      have hC := hq.2 ⟨i.val+k,by omega⟩ ⟨i.val+(k+1),hj⟩ (by simp only; omega) r
      have h := ih (by omega) (by omega)
      have hS : r.succ = (⟨d+1-k,by omega⟩ : Fin (d+2)) := Fin.ext (by dsimp [r]; omega)
      rw [hS] at hC
      exact h.trans hC
  have hAdd : i.val+(j.val-i.val) = j.val := Nat.add_sub_of_le hij
  have h := hP (j.val-i.val) (by rw [hAdd]; exact j.isLt) hRank
  rw [show (⟨i.val+(j.val-i.val),by rw [hAdd]; exact j.isLt⟩ : Fin m) = j from Fin.ext hAdd] at h
  exact h

end HalfSpaceKPZ.Polymer
