module

public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalMelon
public import HalfSpaceKPZ.Polymer.LineEnsembleRightmostGeodesic
public import HalfSpaceKPZ.Polymer.LineEnsembleGapSurgery

/-! # Exact advancement of an adjacent jump by a tropical Pitman step -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- On a two-line segment the optimizing transformed gap is either an
ordinary raw maximum, or a hit of the old running maximum before a new
record. The latter is strictly earlier than every raw maximizing clock. -/
theorem tropicalPitmanPair_clock_cases (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {a s t u : ℝ} (has : a ≤ s) (hu : u ∈ Icc s t)
    (hU : let g := lineEnsembleTropicalPitmanPair f base a
      g (base+1) u-g base u = pitmanRunningMaximum (g (base+1)-g base) s t) :
    let d := f (base+1)-f base
    let A := pitmanRunningMaximum d a s
    let B := pitmanRunningMaximum d s t
    (B ≤ A ∧ d u = B) ∨
      (A < B ∧ d u = A ∧ pitmanRunningMaximum d a u = A ∧
        ∀ v ∈ Icc s t, d v = B → u < v) := by
  intro d A B
  let g := lineEnsembleTropicalPitmanPair f base a
  let M := pitmanRunningMaximum d a
  have hst : s ≤ t := hu.1.trans hu.2
  have hM : M t = max A B := by
    obtain ⟨⟨v,hv,he⟩,hBound⟩ := exists_pitmanRunningMaximum_eq d (has.trans hst)
    obtain ⟨⟨w,hw,hw'⟩,hW⟩ := exists_pitmanRunningMaximum_eq d hst
    apply le_antisymm
    · change d v = M t at he
      rw [← he]
      rcases le_total v s with hvs|hsv
      · exact ((exists_pitmanRunningMaximum_eq d has).2 v ⟨hv.1,hvs⟩).trans (le_max_left _ _)
      · exact (hW v ⟨hsv,hv.2⟩).trans (le_max_right _ _)
    · refine max_le (pitmanRunningMaximum_mono d has hst) ?_
      exact hw'.symm.trans_le (hBound w ⟨has.trans hw.1,hw.2⟩)
  have hg₀ (x : ℝ) : g base x = f base x+M x := by simp [g,lineEnsembleTropicalPitmanPair,M,d]
  have hg₁ (x : ℝ) : g (base+1) x = f (base+1) x-M x := by
    simp [g,lineEnsembleTropicalPitmanPair,M,d,sub_eq_add_neg]
  have hEq : M s+M t+(d u-2*M u) = B := by
    have h := lineEnsembleLastPassage_one_tropicalPitmanPair f base has hst
    rw [lineEnsembleLastPassage_one_eq_gap_max _ _ hst,lineEnsembleLastPassage_one_eq_gap_max _ _ hst] at h
    change g base t-g (base+1) s+pitmanRunningMaximum (g (base+1)-g base) s t =
      f base t-f (base+1) s+B at h
    rw [← hU,hg₀,hg₁,hg₀,hg₁] at h
    change _ at h
    have e : d u = f (base+1) u-f base u := rfl
    rw [e]
    linarith only [h]
  have hMs : A ≤ M u := pitmanRunningMaximum_mono d has hu.1
  have hMt : M u ≤ M t := pitmanRunningMaximum_mono d (has.trans hu.1) hu.2
  have hDu : d u ≤ M u := (exists_pitmanRunningMaximum_eq d (has.trans hu.1)).2 u
    ⟨has.trans hu.1,le_rfl⟩
  rcases le_or_gt B A with hBA|hAB
  · have e : M t = A := hM.trans (max_eq_left hBA)
    rw [e] at hMt hEq
    exact Or.inl ⟨hBA,by linarith only [hEq,hMs,hMt]⟩
  · have e : M t = B := hM.trans (max_eq_right hAB.le)
    rw [e] at hEq
    have hMu : M u = A := by linarith only [hEq,hMs,hDu]
    have hDu' : d u = A := by linarith only [hEq,hMu]
    refine Or.inr ⟨hAB,hDu',hMu,fun v hv hDv ↦ ?_⟩
    by_contra! hn
    have h := (exists_pitmanRunningMaximum_eq d (has.trans hu.1)).2 v ⟨has.trans hv.1,hn⟩
    exact hAB.not_ge (hMu ▸ hDv ▸ h)

/-- An optimal transformed gap clock is at most the rightmost raw gap
clock on the same time interval. -/
theorem tropicalPitmanPair_clock_le_rightmost_raw (f : ℕ → C(ℝ,ℝ)) (base : ℕ)
    {a s t u v : ℝ} (has : a ≤ s) (hu : u ∈ Icc s t)
    (hU : let g := lineEnsembleTropicalPitmanPair f base a
      g (base+1) u-g base u = pitmanRunningMaximum (g (base+1)-g base) s t)
    (hv : v ∈ Icc s t)
    (hV : (f (base+1)-f base) v = pitmanRunningMaximum (f (base+1)-f base) s t)
    (hGreatest : ∀ w ∈ Icc s t,
      (f (base+1)-f base) w = pitmanRunningMaximum (f (base+1)-f base) s t → w ≤ v) :
    u ≤ v := by
  rcases tropicalPitmanPair_clock_cases f base has hu hU with ⟨_,h⟩|⟨_,_,_,h⟩
  · exact hGreatest u hu h
  · exact (h v hv hV).le

private theorem lineEnsembleJumpTimes_update_interior {n : ℕ} {s t : ℝ}
    {p : Fin (n+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes n s t) (i : Fin n) {v : ℝ}
    (hL : p i.castSucc.castSucc ≤ v) (hR : v ≤ p i.succ.succ) :
    Function.update p i.castSucc.succ v ∈ lineEnsembleJumpTimes n s t := by
  let mid := i.castSucc.succ
  let q := Function.update p mid v
  have hn₀ : (0:Fin (n+2)) ≠ mid := by
    intro h
    have h' := congrArg Fin.val h
    simp [mid] at h'
  have hn₁ : Fin.last (n+1) ≠ mid := by
    intro h
    have h' := congrArg Fin.val h
    simp [mid] at h'
    have := i.isLt
    omega
  refine ⟨?_,?_,?_⟩
  · change Monotone q
    intro j k hjk
    rcases eq_or_lt_of_le hjk with rfl|hjk
    · exact le_rfl
    by_cases hj : j = mid
    · subst j
      have hrk : i.succ.succ ≤ k := by
        change i.val+1+1 ≤ k.val
        change i.val+1 < k.val at hjk
        omega
      rw [show q mid = v from Function.update_self _ _ _,show q k = p k from
        Function.update_of_ne hjk.ne' _ _]
      exact hR.trans (hp.1 hrk)
    · by_cases hk : k = mid
      · subst k
        have hjl : j ≤ i.castSucc.castSucc := by
          change j.val ≤ i.val
          change j.val < i.val+1 at hjk
          omega
        rw [show q j = p j from Function.update_of_ne hj _ _,show q mid = v from
          Function.update_self _ _ _]
        exact (hp.1 hjl).trans hL
      · rw [show q j = p j from Function.update_of_ne hj _ _,show q k = p k from
          Function.update_of_ne hk _ _]
        exact hp.1 hjk.le
  · exact (Function.update_of_ne hn₀ _ _).trans hp.2.1
  · exact (Function.update_of_ne hn₁ _ _).trans hp.2.2

private theorem lineEnsemblePathWeight_tropicalPitmanPair_change {n : ℕ}
    (f : ℕ → C(ℝ,ℝ)) (base : ℕ) (i : Fin n) (a : ℝ) (p : Fin (n+2) → ℝ) :
    let r := base+(n-i.succ.val)
    let M := pitmanRunningMaximum (f (r+1)-f r) a
    lineEnsemblePathWeight (lineEnsembleTropicalPitmanPair f r a) base n p -
        lineEnsemblePathWeight f base n p =
      M (p i.castSucc.castSucc)+M (p i.succ.succ)-2*M (p i.castSucc.succ) := by
  intro r M
  let g := lineEnsembleTropicalPitmanPair f r a
  let j₀ := i.castSucc
  let j₁ := i.succ
  have hj : j₀ ≠ j₁ := by
    intro h
    have h' := congrArg Fin.val h
    simp [j₀,j₁] at h'
  have hi : base+(n-j₀.val) = r+1 := by
    have := i.isLt
    dsimp [j₀,r]
    omega
  have hg₀ (z : ℝ) : g r z = f r z+M z := by simp [g,lineEnsembleTropicalPitmanPair,M]
  have hg₁ (z : ℝ) : g (r+1) z = f (r+1) z-M z := by
    simp [g,lineEnsembleTropicalPitmanPair,M,sub_eq_add_neg]
  let A (j : Fin (n+1)) :=
    g (base+(n-j.val)) (p j.succ)-g (base+(n-j.val)) (p j.castSucc) -
      (f (base+(n-j.val)) (p j.succ)-f (base+(n-j.val)) (p j.castSucc))
  let L := M (p j₀.castSucc)-M (p j₀.succ)
  let R := M (p j₁.succ)-M (p j₁.castSucc)
  have e₀ : A j₀ = L := by
    unfold A L
    rw [hi,hg₁,hg₁]
    ring
  have e₁ : A j₁ = R := by
    unfold A R
    change g r (p j₁.succ)-g r (p j₁.castSucc)-
      (f r (p j₁.succ)-f r (p j₁.castSucc)) = _
    rw [hg₀,hg₀]
    ring
  have eOff (j : Fin (n+1)) (h₀ : j ≠ j₀) (h₁ : j ≠ j₁) : A j = 0 := by
    have b₀ : base+(n-j.val) ≠ r := by
      intro h
      apply h₁
      apply Fin.ext
      have hj' := j.isLt
      have hi' := i.isLt
      dsimp [r,j₁] at h ⊢
      omega
    have b₁ : base+(n-j.val) ≠ r+1 := by
      intro h
      apply h₀
      apply Fin.ext
      have hj' := j.isLt
      have hi' := i.isLt
      dsimp [r,j₀] at h ⊢
      omega
    have e : g (base+(n-j.val)) = f (base+(n-j.val)) :=
      lineEnsembleTropicalPitmanPair_off f a b₀ b₁
    simp only [A,e,sub_self]
  change (∑ j : Fin (n+1), (g (base+(n-j.val)) (p j.succ)-g (base+(n-j.val)) (p j.castSucc))) -
    (∑ j : Fin (n+1), (f (base+(n-j.val)) (p j.succ)-f (base+(n-j.val)) (p j.castSucc))) = _
  rw [← Finset.sum_sub_distrib]
  change (∑ j, A j) = _
  calc
    _ = ∑ j : Fin (n+1), ((if j = j₀ then L else 0)+(if j = j₁ then R else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h₀ : j = j₀
      · subst j
        simp [hj,e₀]
      · by_cases h₁ : j = j₁
        · subst j
          simp [hj.symm,e₁]
        · simp [h₀,h₁,eOff j h₀ h₁]
    _ = L+R := by simp [Finset.sum_add_distrib]
    _ = _ := by
      change M (p i.castSucc.castSucc)-M (p i.castSucc.succ)+
        (M (p i.succ.succ)-M (p i.castSucc.succ)) = _
      ring

private theorem lineEnsemblePathWeight_update_interior_eq_gap {n : ℕ}
    (f : ℕ → C(ℝ,ℝ)) (base : ℕ) {s t : ℝ} {p : Fin (n+2) → ℝ}
    (hp : p ∈ lineEnsembleJumpTimes n s t) (i : Fin n) {v : ℝ}
    (hL : p i.castSucc.castSucc ≤ v) (hR : v ≤ p i.succ.succ) :
    let q := Function.update p i.castSucc.succ v
    let d := f (base+(n-i.succ.val)+1)-f (base+(n-i.succ.val))
    lineEnsemblePathWeight f base n q-lineEnsemblePathWeight f base n p =
      d v-d (p i.castSucc.succ) := by
  intro q d
  have hq := lineEnsembleJumpTimes_update_interior hp i hL hR
  have hJ (j : Fin n) (hj : j ∉ ({i}:Finset (Fin n))) :
      p j.castSucc.succ = q j.castSucc.succ := by
    have e : j.castSucc.succ ≠ i.castSucc.succ := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.add_right_cancel_iff] at h'
      exact hj (Finset.mem_singleton.mpr (Fin.ext h'))
    exact (Function.update_of_ne e _ _).symm
  rw [lineEnsemblePathWeight_sub_eq_clockGapSurgery f base n {i} hp hq hJ,Finset.sum_singleton]
  have hI : base+(n-i.val) = base+(n-i.succ.val)+1 := by have := i.isLt; simp; omega
  unfold lineEnsembleClockGap d
  rw [hI,Function.update_self]
  simp only [sub_apply]
  ring

/-- Each jump of a maximizing path maximizes the corresponding line gap
between the two neighboring clocks. -/
theorem lineEnsembleGeodesic_clock_maximizes_gap {n base : ℕ}
    (f : ℕ → C(ℝ,ℝ)) {s t : ℝ} {p : Fin (n+2) → ℝ}
    (hp : p ∈ lineEnsembleGeodesicSet f base n s t) (i : Fin n) :
    let d := f (base+(n-i.succ.val)+1)-f (base+(n-i.succ.val))
    d (p i.castSucc.succ) =
      pitmanRunningMaximum d (p i.castSucc.castSucc) (p i.succ.succ) := by
  intro D
  let u := p i.castSucc.succ
  let x := p i.castSucc.castSucc
  let y := p i.succ.succ
  have hu : u ∈ Icc x y := ⟨hp.1.1 (by change i.val ≤ i.val+1; omega),
    hp.1.1 (by change i.val+1 ≤ i.val+1+1; omega)⟩
  obtain ⟨⟨w,hw,hW⟩,hBound⟩ := exists_pitmanRunningMaximum_eq D (hu.1.trans hu.2)
  apply le_antisymm (hBound u hu)
  have hq := lineEnsembleJumpTimes_update_interior hp.1 i hw.1 hw.2
  have he := lineEnsemblePathWeight_update_interior_eq_gap f base hp.1 i hw.1 hw.2
  have h := lineEnsemblePathWeight_le_lastPassage f base n hq
  rw [hp.2] at h
  rw [← hW]
  change _ - _ = D w-D u at he
  linarith only [he,h]

/-- Applying an adjacent tropical Pitman transform pushes the full
rightmost optimizer weakly earlier in every clock. The transfer replaces
only the clock between the two transformed lines. -/
theorem rightmostLineEnsembleGeodesic_tropicalPitmanPair_le
    (f : ℕ → C(ℝ,ℝ)) (base j l : ℕ) {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    rightmostLineEnsembleGeodesic (lineEnsembleTropicalPitmanPair f (base+j) a) base (j+1+l) hst ≤
      rightmostLineEnsembleGeodesic f base (j+1+l) hst := by
  let n := j+1+l
  let i : Fin n := ⟨l,by omega⟩
  let r := base+j
  let g := lineEnsembleTropicalPitmanPair f r a
  let p := rightmostLineEnsembleGeodesic g base n hst
  let d := f (r+1)-f r
  let D := g (r+1)-g r
  let M := pitmanRunningMaximum d a
  let u := p i.castSucc.succ
  let x := p i.castSucc.castSucc
  let y := p i.succ.succ
  have hRank : base+(n-i.succ.val) = r := by dsimp [n,i,r]; omega
  have hp := (isGreatest_rightmostLineEnsembleGeodesic g base n hst).1
  have hxs : a ≤ x := has.trans (hp.1.2.1 ▸ hp.1.1 (Fin.zero_le _))
  have hu : u ∈ Icc x y := ⟨hp.1.1 (by change i.val ≤ i.val+1; omega),
    hp.1.1 (by change i.val+1 ≤ i.val+1+1; omega)⟩
  have hxy : x ≤ y := hu.1.trans hu.2
  have hU : D u = pitmanRunningMaximum D x y := by
    have h := lineEnsembleGeodesic_clock_maximizes_gap g hp i
    dsimp only at h
    rw [hRank] at h
    exact h
  let W := {w ∈ Icc x y | d w = pitmanRunningMaximum d x y}
  have hWC : IsCompact W := isCompact_Icc.inter_right (isClosed_eq d.continuous continuous_const)
  have hWne : W.Nonempty := (exists_pitmanRunningMaximum_eq d hxy).1
  obtain ⟨v,hv,hGreat⟩ := hWC.exists_isGreatest hWne
  have huv : u ≤ v := tropicalPitmanPair_clock_le_rightmost_raw f r hxs hu hU hv.1 hv.2
    (fun w hw hEq ↦ hGreat ⟨hw,hEq⟩)
  let q := Function.update p i.castSucc.succ v
  have hq : q ∈ lineEnsembleJumpTimes n s t := lineEnsembleJumpTimes_update_interior hp.1 i hv.1.1 hv.1.2
  have hRaw := lineEnsemblePathWeight_update_interior_eq_gap f base hp.1 i hv.1.1 hv.1.2
  change lineEnsemblePathWeight f base n q-lineEnsemblePathWeight f base n p =
    (f (base+(n-i.succ.val)+1)-f (base+(n-i.succ.val))) v -
      (f (base+(n-i.succ.val)+1)-f (base+(n-i.succ.val))) u at hRaw
  rw [hRank] at hRaw
  have hChange := lineEnsemblePathWeight_tropicalPitmanPair_change f base i a p
  change lineEnsemblePathWeight (lineEnsembleTropicalPitmanPair f (base+(n-i.succ.val)) a) base n p -
      lineEnsemblePathWeight f base n p =
    pitmanRunningMaximum (f (base+(n-i.succ.val)+1)-f (base+(n-i.succ.val))) a x+
    pitmanRunningMaximum (f (base+(n-i.succ.val)+1)-f (base+(n-i.succ.val))) a y-
    2*pitmanRunningMaximum (f (base+(n-i.succ.val)+1)-f (base+(n-i.succ.val))) a u at hChange
  rw [hRank] at hChange
  have hg₀ (z : ℝ) : g r z = f r z+M z := by simp [g,lineEnsembleTropicalPitmanPair,M,d]
  have hg₁ (z : ℝ) : g (r+1) z = f (r+1) z-M z := by
    simp [g,lineEnsembleTropicalPitmanPair,M,d,sub_eq_add_neg]
  have hLocal := lineEnsembleLastPassage_one_tropicalPitmanPair f r hxs hxy
  rw [lineEnsembleLastPassage_one_eq_gap_max _ _ hxy,lineEnsembleLastPassage_one_eq_gap_max _ _ hxy] at hLocal
  change g r y-g (r+1) x+pitmanRunningMaximum D x y =
    f r y-f (r+1) x+pitmanRunningMaximum d x y at hLocal
  rw [← hU,← hv.2,hg₀,hg₁] at hLocal
  have hDU : D u = d u-2*M u := by
    change g (r+1) u-g r u = f (r+1) u-f r u-2*M u
    rw [hg₁,hg₀]
    ring
  rw [hDU] at hLocal
  have hW : lineEnsemblePathWeight g base n p = lineEnsemblePathWeight f base n q := by
    change _ - _ = M x+M y-2*M u at hChange
    change _ - _ = d v-d u at hRaw
    linarith only [hChange,hRaw,hLocal]
  have hF := lineEnsembleLastPassage_tropicalPitmanPair f base j l has hst
  have hqF : q ∈ lineEnsembleGeodesicSet f base n s t := by
    refine ⟨hq,?_⟩
    rw [← hW,← hp.2]
    exact hF.symm
  apply le_trans _ ((isGreatest_rightmostLineEnsembleGeodesic f base n hst).2 hqF)
  intro k
  by_cases hk : k = i.castSucc.succ
  · subst k
    change u ≤ q i.castSucc.succ
    rwa [show q i.castSucc.succ = v from Function.update_self _ _ _]
  · exact (Function.update_of_ne hk _ _).ge

/-- Any finite schedule of adjacent Pitman transforms within the active
lines moves all coordinates of the rightmost maximizing clock weakly earlier. -/
theorem rightmostLineEnsembleGeodesic_tropicalPitmanSequence_le
    (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (order : List ℕ) (hOrder : ∀ b ∈ order, base ≤ b ∧ b < base+k)
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    rightmostLineEnsembleGeodesic (lineEnsembleTropicalPitmanSequence f a order) base k hst ≤
      rightmostLineEnsembleGeodesic f base k hst := by
  induction order generalizing f with
  | nil => exact le_rfl
  | cons b order ih =>
    change rightmostLineEnsembleGeodesic
      (lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair f b a) a order) base k hst ≤ _
    refine (ih _ (fun c hc ↦ hOrder c (List.mem_cons_of_mem _ hc))).trans ?_
    obtain ⟨hb,hk⟩ := hOrder b List.mem_cons_self
    let j := b-base
    let l := k-(j+1)
    have hB : b = base+j := by unfold j; omega
    have hK : k = j+1+l := by unfold j l; omega
    rw [hB,hK]
    exact rightmostLineEnsembleGeodesic_tropicalPitmanPair_le f base j l has hst

/-- Transport an optimal path through one adjacent Pitman transform by
choosing an optimum of the transformed gap between its neighbors. -/
theorem lineEnsembleGeodesicSet_tropicalPitmanPair_update {n base : ℕ}
    (f : ℕ → C(ℝ,ℝ)) {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    {p : Fin (n+2) → ℝ} (hp : p ∈ lineEnsembleGeodesicSet f base n s t)
    (i : Fin n) {v : ℝ} (hv : v ∈ Icc (p i.castSucc.castSucc) (p i.succ.succ))
    (hV : let r := base+(n-i.succ.val)
      let g := lineEnsembleTropicalPitmanPair f r a
      let D := g (r+1)-g r
      D v = pitmanRunningMaximum D (p i.castSucc.castSucc) (p i.succ.succ)) :
    Function.update p i.castSucc.succ v ∈ lineEnsembleGeodesicSet
      (lineEnsembleTropicalPitmanPair f (base+(n-i.succ.val)) a) base n s t := by
  let r := base+(n-i.succ.val)
  let g := lineEnsembleTropicalPitmanPair f r a
  let d := f (r+1)-f r
  let D := g (r+1)-g r
  let M := pitmanRunningMaximum d a
  let x := p i.castSucc.castSucc
  let y := p i.succ.succ
  let u := p i.castSucc.succ
  let q := Function.update p i.castSucc.succ v
  have hq := lineEnsembleJumpTimes_update_interior hp.1 i hv.1 hv.2
  have hxs : a ≤ x := has.trans (hp.1.2.1 ▸ hp.1.1 (Fin.zero_le _))
  have hxy : x ≤ y := hv.1.trans hv.2
  have hU : d u = pitmanRunningMaximum d x y :=
    lineEnsembleGeodesic_clock_maximizes_gap f hp i
  have hx : q i.castSucc.castSucc = x := Function.update_of_ne (by
    intro h
    have he := congrArg Fin.val h
    simp at he) _ _
  have hy : q i.succ.succ = y := Function.update_of_ne (by
    intro h
    have he := congrArg Fin.val h
    simp at he) _ _
  have hqv : q i.castSucc.succ = v := Function.update_self _ _ _
  have hg₀ (z : ℝ) : g r z = f r z+M z := by simp [g,lineEnsembleTropicalPitmanPair,M,d]
  have hg₁ (z : ℝ) : g (r+1) z = f (r+1) z-M z := by
    simp [g,lineEnsembleTropicalPitmanPair,M,d,sub_eq_add_neg]
  have hDV : D v = d v-2*M v := by
    change g (r+1) v-g r v = f (r+1) v-f r v-2*M v
    rw [hg₁,hg₀]
    ring
  have hLocal := lineEnsembleLastPassage_one_tropicalPitmanPair f r hxs hxy
  rw [lineEnsembleLastPassage_one_eq_gap_max _ _ hxy,lineEnsembleLastPassage_one_eq_gap_max _ _ hxy] at hLocal
  change g r y-g (r+1) x+pitmanRunningMaximum D x y =
    f r y-f (r+1) x+pitmanRunningMaximum d x y at hLocal
  rw [← hV,← hU,hg₀,hg₁,hDV] at hLocal
  have hRaw := lineEnsemblePathWeight_update_interior_eq_gap f base hp.1 i hv.1 hv.2
  change lineEnsemblePathWeight f base n q-lineEnsemblePathWeight f base n p = d v-d u at hRaw
  have hChange := lineEnsemblePathWeight_tropicalPitmanPair_change f base i a q
  change lineEnsemblePathWeight g base n q-lineEnsemblePathWeight f base n q =
    M (q i.castSucc.castSucc)+M (q i.succ.succ)-2*M (q i.castSucc.succ) at hChange
  rw [hx,hy,hqv] at hChange
  have hO : ∀ j ∈ ([r] : List ℕ), base ≤ j ∧ j < base+n := by
    intro j hj
    rw [List.mem_singleton] at hj
    subst j
    have := i.isLt
    simp only [r,Fin.val_succ]
    omega
  have hF : lineEnsembleLastPassage g base n s t = lineEnsembleLastPassage f base n s t :=
    lineEnsembleLastPassage_tropicalPitmanSequence f base n [r] hO has hst
  refine ⟨hq,hF.trans (hp.2.trans ?_)⟩
  linarith only [hRaw,hChange,hLocal]

end HalfSpaceKPZ.Polymer
