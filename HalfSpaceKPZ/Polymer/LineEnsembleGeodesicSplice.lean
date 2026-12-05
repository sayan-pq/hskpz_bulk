module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageLineCut

/-! # Splicing actual finite optimizing paths at occupied points -/

public section

open Filter Set

namespace HalfSpaceKPZ.Polymer

private theorem lineEnsembleFirstJump_value_le (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s v t : ℝ} (hsv : s ≤ v) (hvt : v ≤ t) :
    (f (base+(k+1)) v-f (base+(k+1)) s)+lineEnsembleLastPassage f base k v t ≤
      lineEnsembleLastPassage f base (k+1) s t := by
  simpa only [lineEnsembleLastPassage_zero f _ hsv,Nat.add_zero] using
    (lineEnsembleLastPassage_lineCut f base k 0 (hsv.trans hvt)).2 v ⟨hsv,hvt⟩

private theorem lineEnsembleJumpTimes_tail_mem {k : ℕ} {s t : ℝ} {q : Fin (k+3) → ℝ}
    (hq : q ∈ lineEnsembleJumpTimes (k+1) s t) :
    Fin.tail q ∈ lineEnsembleJumpTimes k (q (Fin.succ 0)) t :=
  ⟨hq.1.comp (fun _ _ hij ↦ Fin.succ_le_succ_iff.mpr hij),rfl,
    by simpa only [Fin.tail,Fin.succ_last] using hq.2.2⟩

/-- A path occupies line `base+k` between jump numbers `l` and `l+1`.
Cutting it at any point of that interval bounds its weight by the two
last-passage values with that shared endpoint. -/
theorem lineEnsemblePathWeight_le_of_occupied_point (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s t u : ℝ} {q : Fin (k+l+2) → ℝ} (hq : q ∈ lineEnsembleJumpTimes (k+l) s t)
    (hEnter : q ⟨l,by omega⟩ ≤ u) (hExit : u ≤ q ⟨l+1,by omega⟩) :
    lineEnsemblePathWeight f base (k+l) q ≤
      lineEnsembleLastPassage f (base+k) l s u+lineEnsembleLastPassage f base k u t := by
  induction l generalizing s t with
  | zero =>
    have hsu : s ≤ u := by rwa [← hq.2.1]
    have hut : u ≤ t := hExit.trans (hq.2.2 ▸ hq.1 (Fin.le_last _))
    rw [lineEnsembleLastPassage_zero f _ hsu]
    cases k with
    | zero =>
      rw [lineEnsembleLastPassage_zero f _ hut]
      change lineEnsemblePathWeight f base 0 q ≤ _
      unfold lineEnsemblePathWeight
      rw [Fin.sum_univ_succ]
      have h₁ : (0 : Fin 1).succ = Fin.last (0+1) := Fin.ext rfl
      simp only [Fin.sum_univ_zero,Fin.val_zero,Nat.sub_zero,Fin.castSucc_zero,h₁,hq.2.1,hq.2.2,add_zero]
      linarith
    | succ k =>
      let v := q (Fin.succ 0)
      have huv : u ≤ v := hExit
      have hvt : v ≤ t := hq.2.2 ▸ hq.1 (Fin.le_last _)
      have hStep := lineEnsembleFirstJump_value_le f base k huv hvt
      have hTail := lineEnsemblePathWeight_le_lastPassage f base k
        (lineEnsembleJumpTimes_tail_mem hq)
      change lineEnsemblePathWeight f base (k+1) q ≤ _
      rw [lineEnsemblePathWeight_succ,hq.2.1]
      change ((f (base+(k+1))) v-(f (base+(k+1))) s)+_ ≤ _
      linarith only [hStep,hTail]
  | succ l ih =>
    let v := q (Fin.succ 0)
    have hsv : s ≤ v := hq.2.1 ▸ hq.1 (Fin.zero_le _)
    have hvu : v ≤ u := (hq.1 (show (Fin.succ 0 : Fin (k+(l+1)+2)) ≤
      ⟨l+1,by omega⟩ from by change 1 ≤ l+1; omega)).trans hEnter
    have hTailEnter : Fin.tail q ⟨l,by omega⟩ ≤ u := hEnter
    have hTailExit : u ≤ Fin.tail q ⟨l+1,by omega⟩ := hExit
    have hTail := ih (lineEnsembleJumpTimes_tail_mem hq) hTailEnter hTailExit
    have hStep := lineEnsembleFirstJump_value_le f (base+k) l hsv hvu
    change lineEnsemblePathWeight f base (k+l+1) q ≤ _
    rw [lineEnsemblePathWeight_succ,hq.2.1]
    change ((f (base+(k+l+1))) v-(f (base+(k+l+1))) s)+_ ≤ _
    rw [show base+(k+l+1) = base+k+(l+1) by omega]
    linarith only [hTail,hStep]

/-- An actual maximizing path induces equality in the last-passage split
at every point it occupies. -/
theorem lineEnsembleLastPassage_eq_of_geodesic_occupied_point
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s t u : ℝ} {q : Fin (k+l+2) → ℝ}
    (hq : q ∈ lineEnsembleJumpTimes (k+l) s t)
    (hMax : lineEnsembleLastPassage f base (k+l) s t = lineEnsemblePathWeight f base (k+l) q)
    (hEnter : q ⟨l,by omega⟩ ≤ u) (hExit : u ≤ q ⟨l+1,by omega⟩) :
    lineEnsembleLastPassage f base (k+l) s t =
      lineEnsembleLastPassage f (base+k) l s u+lineEnsembleLastPassage f base k u t := by
  have h₀ : s ≤ q ⟨l,by omega⟩ := hq.2.1 ▸ hq.1 (Fin.zero_le _)
  have hsu : s ≤ u := h₀.trans hEnter
  have hut : u ≤ t := hExit.trans (hq.2.2 ▸ hq.1 (Fin.le_last _))
  exact le_antisymm (hMax.trans_le (lineEnsemblePathWeight_le_of_occupied_point f base k l hq hEnter hExit))
    (lineEnsembleLastPassage_through_point_le f base k l hsu hut)

/-- If the starting order and terminal order are opposite, the two
sequences of occupied intervals meet on a common line. -/
theorem lineEnsembleJumpTimes_exists_shared_point {k : ℕ} {p q : Fin (k+2) → ℝ}
    (hq : Monotone q) (hStart : p 0 ≤ q 0)
    (hEnd : q (Fin.last (k+1)) ≤ p (Fin.last (k+1))) :
    ∃ j : Fin (k+1), ∃ v : ℝ, v ∈ Icc (p j.castSucc) (p j.succ) ∧
      v ∈ Icc (q j.castSucc) (q j.succ) := by
  by_contra! hNone
  have hSep (j : Fin (k+1)) (h : p j.castSucc ≤ q j.castSucc) : p j.succ < q j.castSucc := by
    by_contra! h'
    exact hNone j (q j.castSucc) ⟨h,h'⟩ ⟨le_rfl,hq (Fin.castSucc_le_succ j)⟩
  have hLe (i : Fin (k+2)) : p i ≤ q i := by
    induction i using Fin.induction with
    | zero => exact hStart
    | succ j ih => exact (hSep j ih).le.trans (hq (Fin.castSucc_le_succ j))
  have h := (hSep (Fin.last k) (hLe (Fin.last k).castSucc)).trans_le
    (hq (Fin.castSucc_le_succ (Fin.last k)))
  rw [Fin.succ_last] at h
  exact h.not_ge hEnd

/-- Finite paths beginning at different depths still intersect if the deeper
one enters the common block before the other begins and finishes later. -/
theorem lineEnsembleJumpTimes_exists_shared_point_of_different_depth {k l : ℕ}
    {p : Fin (k+l+2) → ℝ} {q : Fin (k+2) → ℝ} (hq : Monotone q)
    (hStart : p ⟨l,by omega⟩ ≤ q 0)
    (hEnd : q (Fin.last (k+1)) ≤ p (Fin.last (k+l+1))) :
    ∃ j : Fin (k+1), ∃ v : ℝ,
      v ∈ Icc (p ⟨l+j.val,by omega⟩) (p ⟨l+j.val+1,by omega⟩) ∧
      v ∈ Icc (q j.castSucc) (q j.succ) := by
  let r (i : Fin (k+2)) := p ⟨l+i.val,by omega⟩
  have h₀ : r 0 ≤ q 0 := hStart
  have h₁ : q (Fin.last (k+1)) ≤ r (Fin.last (k+1)) := by
    have he : (⟨l+(Fin.last (k+1)).val,by omega⟩ : Fin (k+l+2)) = Fin.last (k+l+1) := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    simpa only [r,he] using hEnd
  obtain ⟨j,v,hR,hQ⟩ := lineEnsembleJumpTimes_exists_shared_point hq h₀ h₁
  exact ⟨j,v,hR,hQ⟩

theorem lineEnsembleLastPassage_eq_of_geodesic_occupied_point_at_depth
    (f : ℕ → C(ℝ,ℝ)) (base b d n : ℕ) (hBD : b+d = n)
    {s t u : ℝ} {p : Fin (n+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes n s t)
    (hMax : lineEnsembleLastPassage f base n s t = lineEnsemblePathWeight f base n p)
    (hEnter : p ⟨d,by omega⟩ ≤ u) (hExit : u ≤ p ⟨d+1,by omega⟩) :
    lineEnsembleLastPassage f base n s t =
      lineEnsembleLastPassage f (base+b) d s u+lineEnsembleLastPassage f base b u t := by
  subst n
  exact lineEnsembleLastPassage_eq_of_geodesic_occupied_point f base b d hp hMax hEnter hExit

/-- For paths starting at two different depths, earlier entrance to the
common block and later exit force a crossing. Swapping suffixes at that
point bounds the deeper source's endpoint increment by the shallower one's. -/
theorem lineEnsembleLastPassage_increment_le_of_ordered_entrance
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s r y z : ℝ} {p : Fin (k+l+2) → ℝ}
    {q : Fin (k+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes (k+l) s z)
    (hq : q ∈ lineEnsembleJumpTimes k r y)
    (hpMax : lineEnsembleLastPassage f base (k+l) s z = lineEnsemblePathWeight f base (k+l) p)
    (hqMax : lineEnsembleLastPassage f base k r y = lineEnsemblePathWeight f base k q)
    (hEntry : p ⟨l,by omega⟩ ≤ r) (hyz : y ≤ z) :
    lineEnsembleLastPassage f base (k+l) s z-lineEnsembleLastPassage f base (k+l) s y ≤
      lineEnsembleLastPassage f base k r z-lineEnsembleLastPassage f base k r y := by
  have hStart : p ⟨l,by omega⟩ ≤ q 0 := hq.2.1 ▸ hEntry
  have hEnd : q (Fin.last (k+1)) ≤ p (Fin.last (k+l+1)) := by rw [hq.2.2,hp.2.2]; exact hyz
  obtain ⟨j,u,hP,hQ⟩ := lineEnsembleJumpTimes_exists_shared_point_of_different_depth hq.1 hStart hEnd
  let b := k-j.val
  have hP' := lineEnsembleLastPassage_eq_of_geodesic_occupied_point_at_depth f base b (l+j.val)
    (k+l) (by unfold b; omega) hp hpMax hP.1 hP.2
  have hQ' := lineEnsembleLastPassage_eq_of_geodesic_occupied_point_at_depth f base b j.val
    k (by unfold b; omega) hq hqMax hQ.1 hQ.2
  have hS : s ≤ u := by
    have h₀ : s ≤ p ⟨l+j.val,by omega⟩ := hp.2.1 ▸ hp.1 (Fin.zero_le _)
    exact h₀.trans hP.1
  have hR : r ≤ u := by
    have h₀ : r ≤ q j.castSucc := hq.2.1 ▸ hq.1 (Fin.zero_le _)
    exact h₀.trans hQ.1
  have hY : u ≤ y := hQ.2.trans (hq.2.2 ▸ hq.1 (Fin.le_last _))
  have hZ : u ≤ z := hY.trans hyz
  have hL := lineEnsembleLastPassage_through_point_le f base b (l+j.val) hS hY
  have hU := lineEnsembleLastPassage_through_point_le f base b j.val hR hZ
  rw [show b+(l+j.val) = k+l by unfold b; omega] at hL
  rw [show b+j.val = k by unfold b; omega] at hU
  linarith only [hP',hQ',hL,hU]

/-- If actual maximizing paths to the two endpoints eventually occupy a
common fixed point, the Airy-sheet increment stabilizes at its two suffixes. -/
theorem airySheetLastPassageIncrement_stabilizes_of_geodesic_shared_point
    {f : ℕ → C(ℝ,ℝ)} (x y z u : ℝ) (k : ℕ)
    (h : ∀ᶠ l : ℕ in atTop,
      let s := airySheetLastPassageStart x (k+l)
      ∃ p ∈ lineEnsembleJumpTimes (k+l) s y, ∃ q ∈ lineEnsembleJumpTimes (k+l) s z,
        lineEnsembleLastPassage f 0 (k+l) s y = lineEnsemblePathWeight f 0 (k+l) p ∧
        lineEnsembleLastPassage f 0 (k+l) s z = lineEnsemblePathWeight f 0 (k+l) q ∧
        p ⟨l,by omega⟩ ≤ u ∧ u ≤ p ⟨l+1,by omega⟩ ∧
        q ⟨l,by omega⟩ ≤ u ∧ u ≤ q ⟨l+1,by omega⟩) :
    ∀ᶠ d : ℕ in atTop, airySheetLastPassageIncrement f x y z d =
      lineEnsembleLastPassage f 0 k u z-lineEnsembleLastPassage f 0 k u y := by
  apply airySheetLastPassageIncrement_stabilizes_of_shared_point x y z u k
  filter_upwards [h] with l hl
  obtain ⟨p,hp,q,hq,hpMax,hqMax,hpIn,hpOut,hqIn,hqOut⟩ := hl
  simpa only [Nat.zero_add] using And.intro
    (lineEnsembleLastPassage_eq_of_geodesic_occupied_point f 0 k l hp hpMax hpIn hpOut)
    (lineEnsembleLastPassage_eq_of_geodesic_occupied_point f 0 k l hq hqMax hqIn hqOut)

end HalfSpaceKPZ.Polymer
