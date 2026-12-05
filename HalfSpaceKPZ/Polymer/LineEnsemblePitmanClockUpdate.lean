module

public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanClock

/-! # Exact rightmost path update under an adjacent Pitman transform -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- A Pitman transform changes only the jump between its two lines. Its new
clock is the rightmost transformed gap maximizer between the old neighboring
clocks. -/
theorem rightmostLineEnsembleGeodesic_tropicalPitmanPair_update
    (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (i : Fin n) {a s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) :
    let r := base+(n-i.succ.val)
    let g := lineEnsembleTropicalPitmanPair f r a
    let D := g (r+1)-g r
    let p := rightmostLineEnsembleGeodesic f base n hst
    let x := p i.castSucc.castSucc
    let y := p i.succ.succ
    ∃ v, IsGreatest {w ∈ Icc x y | D w = pitmanRunningMaximum D x y} v ∧
      rightmostLineEnsembleGeodesic g base n hst = Function.update p i.castSucc.succ v := by
  intro r g D p x y
  let q := rightmostLineEnsembleGeodesic g base n hst
  have hp := (isGreatest_rightmostLineEnsembleGeodesic f base n hst).1
  have hq := (isGreatest_rightmostLineEnsembleGeodesic g base n hst).1
  have hxy : x ≤ y := hp.1.1 (by change i.val ≤ i.val+1+1; omega)
  let W := {w ∈ Icc x y | D w = pitmanRunningMaximum D x y}
  have hWC : IsCompact W := isCompact_Icc.inter_right (isClosed_eq D.continuous continuous_const)
  have hWne : W.Nonempty := (exists_pitmanRunningMaximum_eq D hxy).1
  obtain ⟨v,hv⟩ := hWC.exists_isGreatest hWne
  have hv' := lineEnsembleGeodesicSet_tropicalPitmanPair_update f has hst hp i hv.1.1 hv.1.2
  have hLower : Function.update p i.castSucc.succ v ≤ q :=
    (isGreatest_rightmostLineEnsembleGeodesic g base n hst).2 hv'
  have hO : ∀ j ∈ ([r] : List ℕ), base ≤ j ∧ j < base+n := by
    intro j hj
    rw [List.mem_singleton] at hj
    subst j
    have := i.isLt
    simp only [r,Fin.val_succ]
    omega
  have hUpper : q ≤ p :=
    rightmostLineEnsembleGeodesic_tropicalPitmanSequence_le f base n [r] hO has hst
  have hOff (j : Fin (n+2)) (hj : j ≠ i.castSucc.succ) : q j = p j :=
    le_antisymm (hUpper j) ((Function.update_of_ne hj v p).symm.trans_le (hLower j))
  have hx : q i.castSucc.castSucc = x := hOff _ (by
    intro h
    have he := congrArg Fin.val h
    simp at he)
  have hy : q i.succ.succ = y := hOff _ (by
    intro h
    have he := congrArg Fin.val h
    simp at he)
  have hU := lineEnsembleGeodesic_clock_maximizes_gap g hq i
  change D (q i.castSucc.succ) = pitmanRunningMaximum D (q i.castSucc.castSucc) (q i.succ.succ) at hU
  rw [hx,hy] at hU
  have hu : q i.castSucc.succ ∈ Icc x y := by
    rw [← hx,← hy]
    exact ⟨hq.1.1 (by change i.val ≤ i.val+1; omega),hq.1.1 (by change i.val+1 ≤ i.val+1+1; omega)⟩
  have hvu : v ≤ q i.castSucc.succ :=
    (Function.update_self i.castSucc.succ v p).symm.trans_le (hLower _)
  have huv : q i.castSucc.succ ≤ v := hv.2 ⟨hu,hU⟩
  refine ⟨v,hv,?_⟩
  funext j
  change q j = Function.update p i.castSucc.succ v j
  by_cases hj : j = i.castSucc.succ
  · subst j
    rw [Function.update_self]
    exact le_antisymm huv hvu
  · rw [hOff j hj,Function.update_of_ne hj]

/-- Choose the largest time at which a continuous gap attains its maximum
on the given interval. -/
@[expose] def pitmanRightmostGapClock (d : C(ℝ,ℝ)) (x y : ℝ) : ℝ :=
  sSup {w ∈ Icc x y | d w = pitmanRunningMaximum d x y}

theorem isGreatest_pitmanRightmostGapClock (d : C(ℝ,ℝ)) {x y : ℝ}
    (hxy : x ≤ y) :
    IsGreatest {w ∈ Icc x y | d w = pitmanRunningMaximum d x y}
      (pitmanRightmostGapClock d x y) := by
  let W := {w ∈ Icc x y | d w = pitmanRunningMaximum d x y}
  have hWC : IsCompact W := isCompact_Icc.inter_right (isClosed_eq d.continuous continuous_const)
  exact hWC.isGreatest_sSup (exists_pitmanRunningMaximum_eq d hxy).1

/-- Follow an adjacent schedule on paths and on a supplied clock vector.
Only one clock is recomputed at each step. -/
@[expose] def lineEnsembleTropicalPitmanClockSequence
    (base n : ℕ) (a : ℝ) (order : List ℕ)
    (f : ℕ → C(ℝ,ℝ)) (p : Fin (n+2) → ℝ) :
    (ℕ → C(ℝ,ℝ)) × (Fin (n+2) → ℝ) :=
  order.foldl (fun z r ↦
    if hr : base ≤ r ∧ r < base+n then
      let i : Fin n := ⟨n-(r-base+1),by omega⟩
      let g := lineEnsembleTropicalPitmanPair z.1 r a
      let v := pitmanRightmostGapClock (g (r+1)-g r)
        (z.2 i.castSucc.castSucc) (z.2 i.succ.succ)
      (g,Function.update z.2 i.castSucc.succ v)
    else z) (f,p)

/-- Starting with the raw rightmost geodesic, the local clock recursion is
exact throughout every adjacent transform schedule. -/
theorem lineEnsembleTropicalPitmanClockSequence_eq
    (f : ℕ → C(ℝ,ℝ)) (base n : ℕ) (order : List ℕ)
    (hO : ∀ r ∈ order, base ≤ r ∧ r < base+n)
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    lineEnsembleTropicalPitmanClockSequence base n a order f
      (rightmostLineEnsembleGeodesic f base n hst) =
    let g := lineEnsembleTropicalPitmanSequence f a order
    (g,rightmostLineEnsembleGeodesic g base n hst) := by
  induction order generalizing f with
  | nil => rfl
  | cons r order ih =>
    let p := rightmostLineEnsembleGeodesic f base n hst
    have hr := hO r List.mem_cons_self
    let i : Fin n := ⟨n-(r-base+1),by omega⟩
    let g := lineEnsembleTropicalPitmanPair f r a
    let D := g (r+1)-g r
    let x := p i.castSucc.castSucc
    let y := p i.succ.succ
    let v := pitmanRightmostGapClock D x y
    have hxy : x ≤ y := (isGreatest_rightmostLineEnsembleGeodesic f base n hst).1.1.1
      (by change i.val ≤ i.val+1+1; omega)
    have hR : base+(n-i.succ.val) = r := by
      have := hr.1
      have := hr.2
      dsimp [i]
      omega
    have hClock := rightmostLineEnsembleGeodesic_tropicalPitmanPair_update f base n i has hst
    dsimp only at hClock
    rw [hR] at hClock
    obtain ⟨w,hw,hW⟩ := hClock
    have hWV : w = v := hw.unique (isGreatest_pitmanRightmostGapClock D hxy)
    subst w
    have hRec : lineEnsembleTropicalPitmanClockSequence base n a (r::order) f p =
        lineEnsembleTropicalPitmanClockSequence base n a order g (Function.update p i.castSucc.succ v) := by
      unfold lineEnsembleTropicalPitmanClockSequence
      rw [List.foldl_cons,dite_eq_left hr]
    change _ = (lineEnsembleTropicalPitmanSequence g a order,
      rightmostLineEnsembleGeodesic (lineEnsembleTropicalPitmanSequence g a order) base n hst)
    rw [hRec,← hW]
    exact ih g fun j hj ↦ hO j (List.mem_cons_of_mem _ hj)

end HalfSpaceKPZ.Polymer
