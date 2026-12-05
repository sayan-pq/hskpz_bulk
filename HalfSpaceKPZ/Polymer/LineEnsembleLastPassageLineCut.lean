module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageOrder

/-! # Last-passage decomposition at an intermediate line -/

public section

open Filter Set

namespace HalfSpaceKPZ.Polymer

/-- With one line there are no choices of jump times. -/
theorem lineEnsembleLastPassage_zero (f : ℕ → C(ℝ,ℝ)) (base : ℕ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage f base 0 s t = f base t-f base s := by
  obtain ⟨u,hu,he,_⟩ := exists_lineEnsembleLastPassage_maximizer f base 0 hst
  rw [he]
  unfold lineEnsemblePathWeight
  rw [Fin.sum_univ_succ]
  have ht : (0 : Fin 1).succ = Fin.last (0+1) := Fin.ext rfl
  simp only [Fin.sum_univ_zero,Fin.val_zero,Nat.sub_zero,Fin.castSucc_zero,ht,
    hu.2.2,hu.2.1,add_zero]

private theorem lineEnsembleLastPassage_firstJump_max (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    (∃ v ∈ Icc s t, lineEnsembleLastPassage f base (k+1) s t =
      (f (base+(k+1)) v-f (base+(k+1)) s)+lineEnsembleLastPassage f base k v t) ∧
    (∀ v ∈ Icc s t, (f (base+(k+1)) v-f (base+(k+1)) s)+lineEnsembleLastPassage f base k v t ≤
      lineEnsembleLastPassage f base (k+1) s t) := by
  let F (v : ℝ) := (f (base+(k+1)) v-f (base+(k+1)) s)+lineEnsembleLastPassage f base k v t
  have hF : Continuous F := ((f (base+(k+1))).continuous.sub continuous_const).add
    ((continuous_lineEnsembleLastPassage base k).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  rw [lineEnsembleLastPassage_succ_eq_sSup f base k hst]
  obtain ⟨v,hv,he,hm⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.mpr hst) hF.continuousOn
  exact ⟨⟨v,hv,he⟩,fun w hw ↦ (hm w hw).trans_eq he.symm⟩

/-- Cut at the jump into line `base+k`. The maximizing times attain
the sum of the independent last-passage values above and below that cut. -/
theorem lineEnsembleLastPassage_lineCut (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    (∃ v ∈ Icc s t, lineEnsembleLastPassage f base (k+1+l) s t =
      lineEnsembleLastPassage f (base+(k+1)) l s v + lineEnsembleLastPassage f base k v t) ∧
    (∀ v ∈ Icc s t, lineEnsembleLastPassage f (base+(k+1)) l s v +
      lineEnsembleLastPassage f base k v t ≤ lineEnsembleLastPassage f base (k+1+l) s t) := by
  induction l generalizing s t with
  | zero =>
    obtain ⟨hMeet,hBound⟩ := lineEnsembleLastPassage_firstJump_max f base k hst
    constructor
    · obtain ⟨v,hv,he⟩ := hMeet
      exact ⟨v,hv,by rw [lineEnsembleLastPassage_zero f _ hv.1]; exact he⟩
    · intro v hv
      simpa only [Nat.add_zero,lineEnsembleLastPassage_zero f _ hv.1] using hBound v hv
  | succ l ih =>
    let b := base+(k+1)
    have hLine : b+(l+1) = base+(k+1+l+1) := by unfold b; omega
    let G (x y : ℝ) := f (b+(l+1)) y-f (b+(l+1)) x
    let U := lineEnsembleLastPassage f b l
    let V := lineEnsembleLastPassage f base k
    let W := lineEnsembleLastPassage f base (k+1+l)
    let M := lineEnsembleLastPassage f base (k+1+l+1) s t
    have hUP (v : ℝ) (hv : v ∈ Icc s t) :
        lineEnsembleLastPassage f b (l+1) s v + V v t ≤ M := by
      obtain ⟨⟨w,hw,he⟩,_⟩ := lineEnsembleLastPassage_firstJump_max f b l hv.1
      have hCut : U w v + V v t ≤ W w t :=
        (ih (hw.2.trans hv.2)).2 v ⟨hw.2,hv.2⟩
      have hStep : G s w+W w t ≤ M := by
        simpa only [G,W,M,hLine] using
          (lineEnsembleLastPassage_firstJump_max f base (k+1+l) hst).2 w ⟨hw.1,hw.2.trans hv.2⟩
      change lineEnsembleLastPassage f b (l+1) s v = G s w+U w v at he
      rw [he,add_assoc]
      linarith only [hCut,hStep]
    refine ⟨?_,hUP⟩
    obtain ⟨⟨w,hw,hStep⟩,_⟩ := lineEnsembleLastPassage_firstJump_max f base (k+1+l) hst
    obtain ⟨⟨v,hv,hCut⟩,_⟩ := ih hw.2
    have hMeet : M = G s w+(U w v+V v t) := by
      change W w t = U w v+V v t at hCut
      simpa only [M,G,W,hLine,hCut] using hStep
    have hDeep : G s w + U w v ≤ lineEnsembleLastPassage f b (l+1) s v :=
      (lineEnsembleLastPassage_firstJump_max f b l (hw.1.trans hv.1)).2 w ⟨hw.1,hv.1⟩
    refine ⟨v,⟨hw.1.trans hv.1,hv.2⟩,le_antisymm ?_ (hUP v ⟨hw.1.trans hv.1,hv.2⟩)⟩
    change M ≤ _
    rw [hMeet,← add_assoc]
    change G s w + U w v + V v t ≤ lineEnsembleLastPassage f b (l+1) s v + V v t
    linarith only [hDeep]

/-- A maximizing crossing time for the smaller endpoint gives a lower
increment bound. A crossing time for the larger endpoint gives an upper
bound whenever the time also lies before the smaller endpoint. -/
theorem lineEnsembleLastPassage_increment_between_crossings
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s y z u v : ℝ} (huy : u ∈ Icc s y)
    (hvz : v ∈ Icc s z) (hyz : y ≤ z)
    (hu : lineEnsembleLastPassage f base (k+1+l) s y =
      lineEnsembleLastPassage f (base+(k+1)) l s u + lineEnsembleLastPassage f base k u y)
    (hv : lineEnsembleLastPassage f base (k+1+l) s z =
      lineEnsembleLastPassage f (base+(k+1)) l s v + lineEnsembleLastPassage f base k v z) :
    lineEnsembleLastPassage f base k u z - lineEnsembleLastPassage f base k u y ≤
      lineEnsembleLastPassage f base (k+1+l) s z - lineEnsembleLastPassage f base (k+1+l) s y ∧
    (v ≤ y → lineEnsembleLastPassage f base (k+1+l) s z -
      lineEnsembleLastPassage f base (k+1+l) s y ≤
        lineEnsembleLastPassage f base k v z - lineEnsembleLastPassage f base k v y) := by
  have hl := (lineEnsembleLastPassage_lineCut f base k l (huy.1.trans (huy.2.trans hyz))).2
    u ⟨huy.1,huy.2.trans hyz⟩
  constructor
  · rw [hu]
    linarith only [hl]
  · intro hvy
    have hr := (lineEnsembleLastPassage_lineCut f base k l (hvz.1.trans hvy)).2 v ⟨hvz.1,hvy⟩
    rw [hv]
    linarith only [hr]

/-- If maximizing paths to both endpoints use a shared crossing, the
entire prefix cancels from their endpoint increment. -/
theorem lineEnsembleLastPassage_increment_eq_of_shared_crossing
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s y z u : ℝ}
    (hu : lineEnsembleLastPassage f base (k+1+l) s y =
      lineEnsembleLastPassage f (base+(k+1)) l s u + lineEnsembleLastPassage f base k u y)
    (hv : lineEnsembleLastPassage f base (k+1+l) s z =
      lineEnsembleLastPassage f (base+(k+1)) l s u + lineEnsembleLastPassage f base k u z) :
    lineEnsembleLastPassage f base (k+1+l) s z - lineEnsembleLastPassage f base (k+1+l) s y =
      lineEnsembleLastPassage f base k u z - lineEnsembleLastPassage f base k u y := by
  rw [hu,hv]
  ring


/-- Constraining a path to pass through a point on an intermediate line
can only lower its weight. Both restrictions include the shared line. -/
theorem lineEnsembleLastPassage_through_point_le (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ)
    {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) :
    lineEnsembleLastPassage f (base+k) l s u + lineEnsembleLastPassage f base k u t ≤
      lineEnsembleLastPassage f base (k+l) s t := by
  induction l generalizing s u t with
  | zero =>
    rw [lineEnsembleLastPassage_zero f (base+k) hsu,Nat.add_zero]
    cases k with
    | zero =>
      rw [Nat.add_zero,lineEnsembleLastPassage_zero f base hut,
        lineEnsembleLastPassage_zero f base (hsu.trans hut)]
      linarith
    | succ k =>
      obtain ⟨⟨v,hv,he⟩,_⟩ := lineEnsembleLastPassage_firstJump_max f base k hut
      have h := (lineEnsembleLastPassage_firstJump_max f base k (hsu.trans hut)).2 v
        ⟨hsu.trans hv.1,hv.2⟩
      rw [he]
      linarith only [h]
  | succ l ih =>
    obtain ⟨⟨v,hv,he⟩,_⟩ := lineEnsembleLastPassage_firstJump_max f (base+k) l hsu
    have hCut := ih hv.2 hut
    have hTail := (lineEnsembleLastPassage_firstJump_max f base (k+l) (hsu.trans hut)).2 v
      ⟨hv.1,hv.2.trans hut⟩
    rw [show base+(k+l+1) = base+k+(l+1) by omega] at hTail
    rw [he]
    change _ ≤ lineEnsembleLastPassage f base (k+l+1) s t
    linarith only [hCut,hTail]

/-- Two endpoint geodesics going through a common intermediate point have
the same endpoint increment as the two suffix problems from that point. -/
theorem lineEnsembleLastPassage_increment_eq_of_shared_point
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s y z u : ℝ}
    (hy : lineEnsembleLastPassage f base (k+l) s y =
      lineEnsembleLastPassage f (base+k) l s u + lineEnsembleLastPassage f base k u y)
    (hz : lineEnsembleLastPassage f base (k+l) s z =
      lineEnsembleLastPassage f (base+k) l s u + lineEnsembleLastPassage f base k u z) :
    lineEnsembleLastPassage f base (k+l) s z - lineEnsembleLastPassage f base (k+l) s y =
      lineEnsembleLastPassage f base k u z - lineEnsembleLastPassage f base k u y := by
  rw [hy,hz]
  ring

/-- The remaining geometric stabilization input can be given as eventual
coalescence through a common point on one fixed finite line. -/
theorem airySheetLastPassageIncrement_stabilizes_of_shared_point
    {f : ℕ → C(ℝ,ℝ)} (x y z u : ℝ) (k : ℕ)
    (h : ∀ᶠ l : ℕ in atTop,
      let s := airySheetLastPassageStart x (k+l)
      (lineEnsembleLastPassage f 0 (k+l) s y =
        lineEnsembleLastPassage f k l s u + lineEnsembleLastPassage f 0 k u y) ∧
      (lineEnsembleLastPassage f 0 (k+l) s z =
        lineEnsembleLastPassage f k l s u + lineEnsembleLastPassage f 0 k u z)) :
    ∀ᶠ d : ℕ in atTop, airySheetLastPassageIncrement f x y z d =
      lineEnsembleLastPassage f 0 k u z - lineEnsembleLastPassage f 0 k u y := by
  obtain ⟨l,h⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨k+l,fun d hd ↦ ?_⟩
  have hkl : k+(d-k) = d := by omega
  have hD := h (d-k) (by omega)
  rw [← hkl]
  apply lineEnsembleLastPassage_increment_eq_of_shared_point f 0 k (d-k)
  · simpa only [Nat.zero_add] using hD.1
  · simpa only [Nat.zero_add] using hD.2


/-- Bounds on the high-line crossing locations give a deterministic
sandwich between two suffix increments, with no common-path assumption. -/
theorem lineEnsembleLastPassage_increment_sandwich_of_crossing_bracket
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s a b y z u v : ℝ}
    (huy : u ∈ Icc s y) (hvz : v ∈ Icc s z) (hyz : y ≤ z)
    (ha : a ≤ u) (hb : v ≤ b) (hby : b ≤ y)
    (hu : lineEnsembleLastPassage f base (k+1+l) s y =
      lineEnsembleLastPassage f (base+(k+1)) l s u + lineEnsembleLastPassage f base k u y)
    (hv : lineEnsembleLastPassage f base (k+1+l) s z =
      lineEnsembleLastPassage f (base+(k+1)) l s v + lineEnsembleLastPassage f base k v z) :
    lineEnsembleLastPassage f base k a z - lineEnsembleLastPassage f base k a y ≤
      lineEnsembleLastPassage f base (k+1+l) s z - lineEnsembleLastPassage f base (k+1+l) s y ∧
    lineEnsembleLastPassage f base (k+1+l) s z - lineEnsembleLastPassage f base (k+1+l) s y ≤
      lineEnsembleLastPassage f base k b z - lineEnsembleLastPassage f base k b y := by
  obtain ⟨hl,hr⟩ := lineEnsembleLastPassage_increment_between_crossings f base k l huy hvz hyz hu hv
  have hLeft := lineEnsembleLastPassage_add_le_ordered f base k ha huy.2 hyz
  have hRight := lineEnsembleLastPassage_add_le_ordered f base k hb hby hyz
  exact ⟨by linarith only [hl,hLeft],by linarith only [hr (hb.trans hby),hRight]⟩

end HalfSpaceKPZ.Polymer
