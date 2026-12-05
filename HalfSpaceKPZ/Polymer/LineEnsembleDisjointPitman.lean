module

public import HalfSpaceKPZ.Polymer.LineEnsembleDisjointPassage

/-! # Adjacent Pitman transforms preserve disjoint last passage -/

noncomputable section
public section

open Set
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

private def lowerCut {m : ℕ} (L R : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ :=
  if h : 0 < i.val then max (L i) (R ⟨i.val-1,by omega⟩) else L i

private def upperCut {m : ℕ} (L R : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ :=
  if h : i.val < m then min (R i) (L ⟨i.val+1,by omega⟩) else R i

private theorem le_lowerCut {m : ℕ} (L R : Fin (m+1) → ℝ) (i : Fin (m+1)) : L i ≤ lowerCut L R i := by
  unfold lowerCut
  split <;> simp

private theorem upperCut_le {m : ℕ} (L R : Fin (m+1) → ℝ) (i : Fin (m+1)) : upperCut L R i ≤ R i := by
  unfold upperCut
  split <;> simp

private theorem lowerCut_succ {m : ℕ} (L R : Fin (m+1) → ℝ) (i : Fin m) :
    lowerCut L R i.succ = max (L i.succ) (R i.castSucc) := by
  simp only [lowerCut,Fin.val_succ,Nat.zero_lt_succ,dite_eq_left,Nat.add_sub_cancel]
  rfl

private theorem upperCut_castSucc {m : ℕ} (L R : Fin (m+1) → ℝ) (i : Fin m) :
    upperCut L R i.castSucc = min (R i.castSucc) (L i.succ) := by
  simp only [upperCut,Fin.val_castSucc,dite_eq_left i.isLt]
  rfl

private theorem sum_cut_boundary {m : ℕ} (L R : Fin (m+1) → ℝ) (M : ℝ → ℝ) :
    (∑ i, (M (lowerCut L R i)-M (L i))) = ∑ i, (M (R i)-M (upperCut L R i)) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  have hZero : lowerCut L R 0 = L 0 := by simp [lowerCut]
  have hLast : upperCut L R (Fin.last m) = R (Fin.last m) := by
    unfold upperCut
    exact dite_eq_right (by simp only [Fin.val_last,lt_self_iff_false,not_false_eq_true])
  rw [hZero,hLast,sub_self,sub_self,zero_add,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [upperCut_castSucc,lowerCut_succ]
  rcases le_total (L i.succ) (R i.castSucc) with h | h
  · simp only [max_eq_right h,min_eq_right h]
  · simp only [max_eq_left h,min_eq_left h,sub_self]

private def replaceColumn {m d : ℕ} (q : Fin (m+1) → Fin (d+2) → ℝ)
    (j : Fin d) (v : Fin (m+1) → ℝ) (i : Fin (m+1)) (r : Fin (d+2)) : ℝ :=
  if r.val = j.val+1 then v i else q i r

private theorem mem_localCut {m d : ℕ} {s t : Fin (m+1) → ℝ}
    {q : Fin (m+1) → Fin (d+2) → ℝ} (hq : q ∈ disjointLineEnsembleJumpTimes d s t) (j : Fin d) :
    let L := fun i ↦ q i j.castSucc.castSucc
    let R := fun i ↦ q i j.succ.succ
    ∀ i, q i j.castSucc.succ ∈ Icc (lowerCut L R i) (upperCut L R i) := by
  intro L R i
  have hL : L i ≤ q i j.castSucc.succ := (hq.1 i).1 (Fin.castSucc_le_succ _)
  have hR : q i j.castSucc.succ ≤ R i := (hq.1 i).1 (by
    change j.val+1 ≤ j.val+1+1
    omega)
  constructor
  · unfold lowerCut
    split
    · next h =>
      refine max_le hL ?_
      exact hq.2 ⟨i.val-1,by omega⟩ i (by simp only; omega) j.succ
    · exact hL
  · unfold upperCut
    split
    · next h => exact le_min hR (hq.2 i ⟨i.val+1,by omega⟩ rfl j.castSucc)
    · exact hR

private theorem replaceColumn_mem {m d : ℕ} {s t : Fin (m+1) → ℝ}
    {q : Fin (m+1) → Fin (d+2) → ℝ} (hq : q ∈ disjointLineEnsembleJumpTimes d s t) (j : Fin d)
    {v : Fin (m+1) → ℝ}
    (hv : ∀ i, v i ∈ Icc (lowerCut (fun i ↦ q i j.castSucc.castSucc) (fun i ↦ q i j.succ.succ) i)
      (upperCut (fun i ↦ q i j.castSucc.castSucc) (fun i ↦ q i j.succ.succ) i)) :
    replaceColumn q j v ∈ disjointLineEnsembleJumpTimes d s t := by
  have hL (i : Fin (m+1)) : q i j.castSucc.castSucc ≤ v i := (le_lowerCut _ _ i).trans (hv i).1
  have hR (i : Fin (m+1)) : v i ≤ q i j.succ.succ := (hv i).2.trans (upperCut_le _ _ i)
  have hLower {i l : Fin (m+1)} (h : i.val+1 = l.val) : q i j.succ.succ ≤ v l := by
    have hl : 0 < l.val := by omega
    have he : (⟨l.val-1,by omega⟩ : Fin (m+1)) = i := Fin.ext (by simp only; omega)
    have hh := (hv l).1
    rw [lowerCut,dite_eq_left hl,he] at hh
    exact (le_max_right _ _).trans hh
  have hUpper {i l : Fin (m+1)} (h : i.val+1 = l.val) : v i ≤ q l j.castSucc.castSucc := by
    have hi : i.val < m := by have hlt := l.isLt; omega
    have he : (⟨i.val+1,by omega⟩ : Fin (m+1)) = l := Fin.ext h
    have hh := (hv i).2
    rw [upperCut,dite_eq_left hi,he] at hh
    exact hh.trans (min_le_right _ _)
  refine ⟨fun i ↦ ?_,fun i l hil r ↦ ?_⟩
  · refine ⟨Fin.monotone_iff_le_succ.mpr fun r ↦ ?_,?_,?_⟩
    · by_cases h₀ : r.val = j.val
      · have he : r = j.castSucc := Fin.ext h₀
        subst r
        simpa only [replaceColumn,Fin.val_castSucc,Fin.val_succ,ite_eq_right (by omega : j.val ≠ j.val+1),ite_true]
          using hL i
      · by_cases h₁ : r.val = j.val+1
        · have he : r = j.succ := Fin.ext h₁
          subst r
          simpa only [replaceColumn,Fin.val_castSucc,Fin.val_succ,ite_eq_right (by omega : j.val+1+1 ≠ j.val+1),ite_true]
            using hR i
        · simp only [replaceColumn,Fin.val_castSucc,Fin.val_succ,ite_eq_right h₁,
            ite_eq_right (by omega : r.val+1 ≠ j.val+1)]
          exact (hq.1 i).1 (Fin.castSucc_le_succ _)
    · simp only [replaceColumn,Fin.val_zero,ite_eq_right (by omega : 0 ≠ j.val+1),(hq.1 i).2.1]
    · have hn : d+1 ≠ j.val+1 := by have hj := j.isLt; omega
      simp only [replaceColumn,Fin.val_last,ite_eq_right hn,(hq.1 i).2.2]
  · by_cases h₀ : r.val = j.val
    · have he : r = j.castSucc := Fin.ext h₀
      subst r
      simpa only [replaceColumn,Fin.val_castSucc,Fin.val_succ,ite_eq_right (by omega : j.val ≠ j.val+1),ite_true]
        using hUpper hil
    · by_cases h₁ : r.val = j.val+1
      · have he : r = j.succ := Fin.ext h₁
        subst r
        simpa only [replaceColumn,Fin.val_castSucc,Fin.val_succ,ite_eq_right (by omega : j.val+1+1 ≠ j.val+1),ite_true]
          using hLower hil
      · simp only [replaceColumn,Fin.val_castSucc,Fin.val_succ,ite_eq_right h₁,
          ite_eq_right (by omega : r.val+1 ≠ j.val+1)]
        exact hq.2 i l hil r

private def twoLineWeight (f : ℕ → C(ℝ,ℝ)) (b : ℕ) (l v r : ℝ) : ℝ :=
  f (b+1) v-f (b+1) l + (f b r-f b v)

private theorem exists_twoLineWeight_max (f : ℕ → C(ℝ,ℝ)) (b : ℕ) {l r : ℝ} (hlr : l ≤ r) :
    ∃ v ∈ Icc l r, twoLineWeight f b l v r = lineEnsembleLastPassage f b 1 l r := by
  obtain ⟨⟨v,hv,h⟩,-⟩ := lineEnsembleLastPassage_lineCut f b 0 0 hlr
  refine ⟨v,hv,?_⟩
  simpa only [Nat.zero_add,Nat.add_zero,lineEnsembleLastPassage_zero f _ hv.1,
    lineEnsembleLastPassage_zero f _ hv.2,twoLineWeight] using h.symm

private theorem twoLineWeight_le (f : ℕ → C(ℝ,ℝ)) (b : ℕ) {l v r : ℝ} (hv : v ∈ Icc l r) :
    twoLineWeight f b l v r ≤ lineEnsembleLastPassage f b 1 l r := by
  have h := (lineEnsembleLastPassage_lineCut f b 0 0 (hv.1.trans hv.2)).2 v hv
  simpa only [Nat.zero_add,Nat.add_zero,lineEnsembleLastPassage_zero f _ hv.1,
    lineEnsembleLastPassage_zero f _ hv.2,twoLineWeight] using h

private theorem twoLineWeight_expand (f : ℕ → C(ℝ,ℝ)) (b : ℕ) (l l' v r' r : ℝ) :
    twoLineWeight f b l v r = twoLineWeight f b l' v r' +
      (f (b+1) l'-f (b+1) l + (f b r-f b r')) := by
  unfold twoLineWeight
  ring

private theorem pathWeight_sub_eq_twoLineWeight_sub {d : ℕ} (base : ℕ) (j : Fin d)
    (f g : ℕ → C(ℝ,ℝ)) (p q : Fin (d+2) → ℝ)
    (hLines : ∀ i, i ≠ base+(d-(j.val+1)) → i ≠ base+(d-(j.val+1))+1 → g i = f i)
    (hClocks : ∀ r, r.val ≠ j.val+1 → q r = p r) :
    lineEnsemblePathWeight g base d q-lineEnsemblePathWeight f base d p =
      twoLineWeight g (base+(d-(j.val+1))) (q j.castSucc.castSucc) (q j.castSucc.succ) (q j.succ.succ) -
      twoLineWeight f (base+(d-(j.val+1))) (p j.castSucc.castSucc) (p j.castSucc.succ) (p j.succ.succ) := by
  classical
  let W (h : ℕ → C(ℝ,ℝ)) (u : Fin (d+2) → ℝ) (r : Fin (d+1)) :=
    h (base+(d-r.val)) (u r.succ) - h (base+(d-r.val)) (u r.castSucc)
  let S : Finset (Fin (d+1)) := {j.castSucc,j.succ}
  have hS : ∑ r ∈ S, (W g q r-W f p r) = ∑ r : Fin (d+1), (W g q r-W f p r) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    have hr₀ : r.val ≠ j.val := fun h ↦ hr (by simp [S,show r = j.castSucc from Fin.ext h])
    have hr₁ : r.val ≠ j.val+1 := fun h ↦ hr (by simp [S,show r = j.succ from Fin.ext h])
    have hr₂ := r.isLt
    have hj := j.isLt
    dsimp only [W]
    rw [hLines _ (by omega) (by omega),hClocks r.succ (by simpa only [Fin.val_succ] using
      (show r.val+1 ≠ j.val+1 by omega)),hClocks r.castSucc (by simpa only [Fin.val_castSucc] using hr₁),sub_self]
  change (∑ r, W g q r)-(∑ r, W f p r) = _
  rw [← Finset.sum_sub_distrib,← hS]
  have hDiff : j.castSucc ≠ j.succ := fun h ↦ by
    have h' := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at h'
    omega
  have hMem : j.castSucc ∉ ({j.succ} : Finset (Fin (d+1))) := Finset.notMem_singleton.mpr hDiff
  simp only [S,Finset.sum_insert hMem,Finset.sum_singleton,W,
    Fin.val_castSucc,Fin.val_succ,← Fin.castSucc_succ,twoLineWeight]
  rw [show base+(d-j.val) = base+(d-(j.val+1))+1 by have hj := j.isLt; omega]
  ring

private theorem disjointWeight_sub_eq_twoLineWeight_sub {m d : ℕ} (base : ℕ) (j : Fin d)
    (f g : ℕ → C(ℝ,ℝ)) (p q : Fin (m+1) → Fin (d+2) → ℝ)
    (hLines : ∀ i, i ≠ base+(d-(j.val+1)) → i ≠ base+(d-(j.val+1))+1 → g i = f i)
    (hClocks : ∀ i r, r.val ≠ j.val+1 → q i r = p i r) :
    disjointLineEnsemblePathWeight g base d q-disjointLineEnsemblePathWeight f base d p =
      ∑ i, (twoLineWeight g (base+(d-(j.val+1))) (q i j.castSucc.castSucc) (q i j.castSucc.succ) (q i j.succ.succ) -
        twoLineWeight f (base+(d-(j.val+1))) (p i j.castSucc.castSucc) (p i j.castSucc.succ) (p i j.succ.succ)) := by
  rw [disjointLineEnsemblePathWeight,disjointLineEnsemblePathWeight,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ pathWeight_sub_eq_twoLineWeight_sub base j f g _ _ hLines (hClocks i)

private theorem replaceColumn_twoLineWeight {m d : ℕ} (b : ℕ) (j : Fin d) (f : ℕ → C(ℝ,ℝ))
    (q : Fin (m+1) → Fin (d+2) → ℝ) (v : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    twoLineWeight f b (replaceColumn q j v i j.castSucc.castSucc) (replaceColumn q j v i j.castSucc.succ)
      (replaceColumn q j v i j.succ.succ) = twoLineWeight f b (q i j.castSucc.castSucc) (v i) (q i j.succ.succ) := by
  simp only [replaceColumn,Fin.val_castSucc,Fin.val_succ,ite_true,
    ite_eq_right (by omega : j.val ≠ j.val+1),ite_eq_right (by omega : j.val+1+1 ≠ j.val+1)]

private theorem exists_pitman_disjoint_replacements {m d : ℕ} (base : ℕ) (j : Fin d)
    (f : ℕ → C(ℝ,ℝ)) {a : ℝ} {s t : Fin (m+1) → ℝ} (ha : ∀ i, a ≤ s i)
    {q : Fin (m+1) → Fin (d+2) → ℝ} (hq : q ∈ disjointLineEnsembleJumpTimes d s t) :
    let g := lineEnsembleTropicalPitmanPair f (base+(d-(j.val+1))) a
    ∃ pF ∈ disjointLineEnsembleJumpTimes d s t, ∃ pG ∈ disjointLineEnsembleJumpTimes d s t,
      disjointLineEnsemblePathWeight f base d q ≤ disjointLineEnsemblePathWeight f base d pF ∧
      disjointLineEnsemblePathWeight g base d q ≤ disjointLineEnsemblePathWeight g base d pG ∧
      disjointLineEnsemblePathWeight f base d pF = disjointLineEnsemblePathWeight g base d pG := by
  intro g
  let b := base+(d-(j.val+1))
  let L (i : Fin (m+1)) := q i j.castSucc.castSucc
  let R (i : Fin (m+1)) := q i j.succ.succ
  let l := lowerCut L R
  let r := upperCut L R
  let M := pitmanRunningMaximum (f (b+1)-f b) a
  have hQ : ∀ i, q i j.castSucc.succ ∈ Icc (l i) (r i) := mem_localCut hq j
  have hLR (i : Fin (m+1)) : l i ≤ r i := (hQ i).1.trans (hQ i).2
  have haL (i : Fin (m+1)) : a ≤ l i := (ha i).trans
    (((hq.1 i).2.1.symm.trans_le ((hq.1 i).1 (Fin.zero_le _))).trans (le_lowerCut L R i))
  choose vF hvF hMF using fun i ↦ exists_twoLineWeight_max f b (hLR i)
  choose vG hvG hMG using fun i ↦ exists_twoLineWeight_max g b (hLR i)
  refine ⟨replaceColumn q j vF,replaceColumn_mem hq j hvF,replaceColumn q j vG,replaceColumn_mem hq j hvG,?_,?_,?_⟩
  · apply sub_nonneg.mp
    rw [disjointWeight_sub_eq_twoLineWeight_sub base j f f _ _ (fun _ _ _ ↦ rfl)
      (fun i r hr ↦ by simp only [replaceColumn,ite_eq_right hr])]
    apply Finset.sum_nonneg
    intro i _
    rw [replaceColumn_twoLineWeight,twoLineWeight_expand f b (L i) (l i) (vF i) (r i) (R i),
      twoLineWeight_expand f b (L i) (l i) (q i j.castSucc.succ) (r i) (R i),hMF i]
    linarith only [twoLineWeight_le f b (hQ i)]
  · apply sub_nonneg.mp
    rw [disjointWeight_sub_eq_twoLineWeight_sub base j g g _ _ (fun _ _ _ ↦ rfl)
      (fun i r hr ↦ by simp only [replaceColumn,ite_eq_right hr])]
    apply Finset.sum_nonneg
    intro i _
    rw [replaceColumn_twoLineWeight,twoLineWeight_expand g b (L i) (l i) (vG i) (r i) (R i),
      twoLineWeight_expand g b (L i) (l i) (q i j.castSucc.succ) (r i) (R i),hMG i]
    linarith only [twoLineWeight_le g b (hQ i)]
  · symm
    apply sub_eq_zero.mp
    rw [disjointWeight_sub_eq_twoLineWeight_sub base j f g _ _
      (fun i h₀ h₁ ↦ lineEnsembleTropicalPitmanPair_off f a h₀ h₁)
      (fun i r hr ↦ by simp only [replaceColumn,ite_eq_right hr])]
    have hg₀ (u : ℝ) : g b u = f b u+M u := by simp [g,b,M,lineEnsembleTropicalPitmanPair]
    have hg₁ (u : ℝ) : g (b+1) u = f (b+1) u-M u := by
      simp [g,b,M,lineEnsembleTropicalPitmanPair,sub_eq_add_neg]
    calc
      _ = ∑ i, ((M (R i)-M (r i))-(M (l i)-M (L i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [replaceColumn_twoLineWeight,replaceColumn_twoLineWeight,
          twoLineWeight_expand g b (L i) (l i) (vG i) (r i) (R i),
          twoLineWeight_expand f b (L i) (l i) (vF i) (r i) (R i),hMG i,hMF i,
          lineEnsembleLastPassage_one_tropicalPitmanPair f b (haL i) (hLR i),hg₀,hg₀,hg₁,hg₁]
        ring
      _ = 0 := by rw [Finset.sum_sub_distrib,sum_cut_boundary L R M,sub_self]

/-- A Pitman transform changes only one clock per path. The allowed interval
for that clock is determined by the two neighboring paths, and the
boundary terms cancel after summing over the paths. -/
theorem disjointLineEnsembleLastPassage_tropicalPitmanPair {m d : ℕ} (base : ℕ) (j : Fin d)
    (f : ℕ → C(ℝ,ℝ)) {a : ℝ} {s t : Fin m → ℝ} (ha : ∀ i, a ≤ s i)
    (hne : (disjointLineEnsembleJumpTimes d s t).Nonempty) :
    disjointLineEnsembleLastPassage (lineEnsembleTropicalPitmanPair f (base+(d-(j.val+1))) a) base d s t =
      disjointLineEnsembleLastPassage f base d s t := by
  cases m with
  | zero =>
    have h (G : ℕ → C(ℝ,ℝ)) : disjointLineEnsembleLastPassage G base d s t = 0 := by
      obtain ⟨q,_,hq⟩ := exists_disjointLineEnsembleLastPassage_maximizer G base d hne
      simpa [disjointLineEnsemblePathWeight] using hq
    rw [h,h]
  | succ m =>
    let g := lineEnsembleTropicalPitmanPair f (base+(d-(j.val+1))) a
    obtain ⟨qF,hF,hMF⟩ := exists_disjointLineEnsembleLastPassage_maximizer f base d hne
    obtain ⟨qG,hG,hMG⟩ := exists_disjointLineEnsembleLastPassage_maximizer g base d hne
    obtain ⟨pF,_,pG,hpG,hFF,_,heF⟩ := exists_pitman_disjoint_replacements base j f ha hF
    obtain ⟨rF,hrF,rG,_,_,hGG,heG⟩ := exists_pitman_disjoint_replacements base j f ha hG
    exact le_antisymm (hMG.trans_le (hGG.trans (heG.symm.trans_le (disjointLineEnsemblePathWeight_le_lastPassage f base d hrF))))
      (hMF.trans_le (hFF.trans (heF.trans_le (disjointLineEnsemblePathWeight_le_lastPassage g base d hpG))))

/-- The finite melon preserves disjoint last passage through the whole
active block, with staggered starts and ends. -/
theorem disjointLineEnsembleLastPassage_tropicalMelon {m : ℕ} (f : ℕ → C(ℝ,ℝ)) (base d : ℕ)
    {a : ℝ} {s t : Fin m → ℝ} (ha : ∀ i, a ≤ s i) (hne : (disjointLineEnsembleJumpTimes d s t).Nonempty) :
    disjointLineEnsembleLastPassage (lineEnsembleTropicalMelon f base d a) base d s t =
      disjointLineEnsembleLastPassage f base d s t := by
  have hSeq (order : List ℕ) (hOrder : ∀ b ∈ order, base ≤ b ∧ b < base+d) (f : ℕ → C(ℝ,ℝ)) :
      disjointLineEnsembleLastPassage (lineEnsembleTropicalPitmanSequence f a order) base d s t =
        disjointLineEnsembleLastPassage f base d s t := by
    induction order generalizing f with
    | nil => rfl
    | cons b bs ih =>
      change disjointLineEnsembleLastPassage
        (lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair f b a) a bs) base d s t = _
      rw [ih (fun i hi ↦ hOrder i (List.mem_cons_of_mem _ hi))]
      obtain ⟨hb,hbd⟩ := hOrder b List.mem_cons_self
      let j : Fin d := ⟨d-(b-base)-1,by omega⟩
      have he : b = base+(d-(j.val+1)) := by dsimp [j]; omega
      rw [he]
      exact disjointLineEnsembleLastPassage_tropicalPitmanPair base j f ha hne
  exact hSeq _ (mem_lineEnsembleTropicalMelonOrder base d) f

end HalfSpaceKPZ.Polymer
