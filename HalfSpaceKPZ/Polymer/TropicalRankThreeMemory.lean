module

public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalMelon

/-! # The actual rank-three tropical sweep and its hidden interlacing state -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- Rank-three tropical output and the two suffix shapes. All rows are
written from largest to smallest. -/
structure TropicalRankThreeState where
  upper : Fin 3 → ℝ
  middle : Fin 2 → ℝ
  bottom : ℝ

/-- The two suffix shapes and the actual rank-three melon. -/
@[expose] def tropicalRankThreeState (f : ℕ → C(ℝ,ℝ)) (a t : ℝ) : TropicalRankThreeState :=
  let f₁ := lineEnsembleTropicalPitmanPair f 1 a
  ⟨![lineEnsembleTropicalMelon f 0 2 a 0 t,lineEnsembleTropicalMelon f 0 2 a 1 t,
    lineEnsembleTropicalMelon f 0 2 a 2 t], ![f₁ 1 t,f₁ 2 t], f 2 t⟩

theorem tropicalRankThree_melon_eq (f : ℕ → C(ℝ,ℝ)) (a : ℝ) :
    lineEnsembleTropicalMelon f 0 2 a =
      lineEnsembleTropicalPitmanPair
        (lineEnsembleTropicalPitmanPair (lineEnsembleTropicalPitmanPair f 1 a) 0 a) 1 a := rfl

/-- Recover an original input height from the three rows of the hidden state. -/
@[expose] def tropicalRankThreeInputHeight (x : TropicalRankThreeState) (i : ℕ) : ℝ :=
  if i = 0 then x.upper 0+x.upper 1+x.upper 2-x.middle 0-x.middle 1
  else if i = 1 then x.middle 0+x.middle 1-x.bottom
  else x.bottom

/-- Recover the three current running maxima, in the order they are used
by the rank-three tropical sweep. -/
@[expose] def tropicalRankThreeMaxima (x : TropicalRankThreeState) : ℝ × ℝ × ℝ :=
  (x.bottom-x.middle 1,x.middle 0+x.middle 1-x.upper 1-x.upper 2,x.middle 1-x.upper 2)

private theorem tropicalRankThreeState_coordinates (f : ℕ → C(ℝ,ℝ)) (a t : ℝ) :
    let f₁ := lineEnsembleTropicalPitmanPair f 1 a
    let f₂ := lineEnsembleTropicalPitmanPair f₁ 0 a
    let A := pitmanRunningMaximum (f 2-f 1) a t
    let B := pitmanRunningMaximum (f₁ 1-f₁ 0) a t
    let C := pitmanRunningMaximum (f₂ 2-f₂ 1) a t
    let x := tropicalRankThreeState f a t
    x.upper 0 = f 0 t+B ∧ x.upper 1 = f 1 t+A-B+C ∧ x.upper 2 = f 2 t-A-C ∧
      x.middle 0 = f 1 t+A ∧ x.middle 1 = f 2 t-A ∧ x.bottom = f 2 t := by
  intro f₁ f₂ A B C x
  have h₁ : f₁ 1 t = f 1 t+A := rfl
  have h₂ : f₁ 2 t = f 2 t-A := by change f 2 t+(-A) = _; ring
  have h₀ : f₁ 0 t = f 0 t := by change f 0 t+0 = _; exact add_zero _
  have h₂₁ : f₂ 1 t = f₁ 1 t-B := by change f₁ 1 t+(-B) = _; ring
  have h₂₂ : f₂ 2 t = f₁ 2 t := by change f₁ 2 t+0 = _; exact add_zero _
  refine ⟨?_,?_,?_,h₁,h₂,rfl⟩
  · change lineEnsembleTropicalMelon f 0 2 a 0 t = _
    rw [tropicalRankThree_melon_eq,lineEnsembleTropicalPitmanPair_off f₂ a (by decide) (by decide)]
    change f₁ 0 t+B = _
    rw [h₀]
  · change lineEnsembleTropicalMelon f 0 2 a 1 t = _
    rw [tropicalRankThree_melon_eq]
    change f₂ 1 t+C = _
    rw [h₂₁,h₁]
  · change lineEnsembleTropicalMelon f 0 2 a 2 t = _
    rw [tropicalRankThree_melon_eq]
    change f₂ 2 t+(-C) = _
    rw [h₂₂,h₂]
    ring

theorem tropicalRankThreeInputHeight_state (f : ℕ → C(ℝ,ℝ)) (a t : ℝ) {i : ℕ} (hi : i < 3) :
    tropicalRankThreeInputHeight (tropicalRankThreeState f a t) i = f i t := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := tropicalRankThreeState_coordinates f a t
  interval_cases i <;> simp [tropicalRankThreeInputHeight]
  · rw [h₀,h₁,h₂,h₃,h₄]; ring
  · rw [h₃,h₄,h₅]; ring
  · exact h₅

theorem tropicalRankThreeMaxima_state (f : ℕ → C(ℝ,ℝ)) (a t : ℝ) :
    let f₁ := lineEnsembleTropicalPitmanPair f 1 a
    let f₂ := lineEnsembleTropicalPitmanPair f₁ 0 a
    tropicalRankThreeMaxima (tropicalRankThreeState f a t) =
      (pitmanRunningMaximum (f 2-f 1) a t,pitmanRunningMaximum (f₁ 1-f₁ 0) a t,
        pitmanRunningMaximum (f₂ 2-f₂ 1) a t) := by
  intro f₁ f₂
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := tropicalRankThreeState_coordinates f a t
  unfold tropicalRankThreeMaxima
  rw [h₁,h₂,h₃,h₄,h₅]
  apply Prod.ext
  · dsimp only
    ring
  · apply Prod.ext <;> dsimp only <;> ring

/-- Apply the adjacent tropical Pitman map with a previously attained maximum. -/
@[expose] def tropicalPitmanPairFromMaximum (g : ℕ → C(ℝ,ℝ)) (base : ℕ) (old : ℝ) (i : ℕ) : C(ℝ,ℝ) :=
  let M := fun t ↦ max old (pitmanRunningMaximum (g (base+1)-g base) 0 t)
  ⟨fun t ↦ g i t + (if i = base then M t else if i = base+1 then -M t else 0),
    (g i).continuous.add (by
      have hM : Continuous M := continuous_const.max (continuous_pitmanRunningMaximum _ _)
      split_ifs <;> first | exact hM | exact hM.neg | exact continuous_const)⟩

theorem pitmanRunningMaximum_cut_eq {f g : C(ℝ,ℝ)} {a s t : ℝ}
    (has : a ≤ s) (ht : 0 ≤ t) (hg : ∀ v ≥ 0, g v = f (s+v)) :
    pitmanRunningMaximum f a (s+t) = max (pitmanRunningMaximum f a s) (pitmanRunningMaximum g 0 t) := by
  have hst : s ≤ s+t := le_add_of_nonneg_right ht
  have hat : a ≤ s+t := has.trans hst
  apply le_antisymm
  · obtain ⟨v,hv,hv'⟩ := (exists_pitmanRunningMaximum_eq f hat).1
    rw [← hv']
    rcases le_total v s with hvs | hsv
    · exact ((exists_pitmanRunningMaximum_eq f has).2 v ⟨hv.1,hvs⟩).trans (le_max_left _ _)
    · have h0 : 0 ≤ v-s := sub_nonneg.mpr hsv
      have hV : v-s ∈ Icc 0 t := ⟨h0,by linarith only [hv.2]⟩
      have hMax := (exists_pitmanRunningMaximum_eq g ht).2 (v-s) hV
      rw [hg (v-s) h0,show s+(v-s) = v by ring] at hMax
      exact hMax.trans (le_max_right _ _)
  · apply max_le (pitmanRunningMaximum_mono f has hst)
    obtain ⟨v,hv,hv'⟩ := (exists_pitmanRunningMaximum_eq g ht).1
    rw [← hv',hg v hv.1]
    exact (exists_pitmanRunningMaximum_eq f hat).2 (s+v)
      ⟨has.trans (le_add_of_nonneg_right hv.1),by linarith only [hv.2]⟩

/-- Recenter a Pitman pair at a later time with its running maximum as memory. -/
theorem tropicalPitmanPairFromMaximum_cut_of_shifts {f g : ℕ → C(ℝ,ℝ)} {a s t : ℝ}
    (has : a ≤ s) (ht : 0 ≤ t) {base i : ℕ}
    (hgLower : ∀ v ≥ 0, g (base+1) v = f (base+1) (s+v))
    (hgUpper : ∀ v ≥ 0, g base v = f base (s+v))
    (hgAt : g i t = f i (s+t)) :
    tropicalPitmanPairFromMaximum g base (pitmanRunningMaximum (f (base+1)-f base) a s) i t =
      lineEnsembleTropicalPitmanPair f base a i (s+t) := by
  have hm := pitmanRunningMaximum_cut_eq (f := f (base+1)-f base) (g := g (base+1)-g base) has ht
    (fun v hv ↦ by rw [sub_apply,sub_apply,hgLower v hv,hgUpper v hv])
  simp only [tropicalPitmanPairFromMaximum,lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,hgAt,← hm]

private theorem tropicalPitmanPairFromMaximum_cut {f g : ℕ → C(ℝ,ℝ)} {a s t : ℝ}
    (has : a ≤ s) (ht : 0 ≤ t) {base i : ℕ} (hb : base+1 < 3) (hi : i < 3)
    (hg : ∀ j < 3, ∀ v ≥ 0, g j v = f j (s+v)) :
    tropicalPitmanPairFromMaximum g base (pitmanRunningMaximum (f (base+1)-f base) a s) i t =
      lineEnsembleTropicalPitmanPair f base a i (s+t) :=
  tropicalPitmanPairFromMaximum_cut_of_shifts has ht (hg _ hb) (hg _ (by omega)) (hg i hi t ht)

/-- Continue the actual three-step sweep using only the current interlacing
state and the three input increments from the cut onward. -/
@[expose] def tropicalRankThreeUpdate (x : TropicalRankThreeState) (g : ℕ → C(ℝ,ℝ)) (t : ℝ) :
    TropicalRankThreeState :=
  let f₀ (i : ℕ) := g i + ContinuousMap.const ℝ (tropicalRankThreeInputHeight x i)
  let m := tropicalRankThreeMaxima x
  let f₁ := tropicalPitmanPairFromMaximum f₀ 1 m.1
  let f₂ := tropicalPitmanPairFromMaximum f₁ 0 m.2.1
  let f₃ := tropicalPitmanPairFromMaximum f₂ 1 m.2.2
  ⟨![f₃ 0 t,f₃ 1 t,f₃ 2 t], ![f₁ 1 t,f₁ 2 t], f₀ 2 t⟩

/-- The finite-memory update agrees exactly with the suffix shapes of the
original sweep. The supplied paths are increments from the cut. -/
theorem tropicalRankThreeUpdate_eq_state (f : ℕ → C(ℝ,ℝ)) (g : ℕ → C(ℝ,ℝ))
    {a s t : ℝ} (has : a ≤ s) (ht : 0 ≤ t)
    (hg : ∀ i < 3, ∀ v ≥ 0, g i v = f i (s+v)-f i s) :
    tropicalRankThreeUpdate (tropicalRankThreeState f a s) g t = tropicalRankThreeState f a (s+t) := by
  let x := tropicalRankThreeState f a s
  let f₁ := lineEnsembleTropicalPitmanPair f 1 a
  let f₂ := lineEnsembleTropicalPitmanPair f₁ 0 a
  let f₃ := lineEnsembleTropicalPitmanPair f₂ 1 a
  let g₀ (i : ℕ) := g i + ContinuousMap.const ℝ (tropicalRankThreeInputHeight x i)
  let g₁ := tropicalPitmanPairFromMaximum g₀ 1 (tropicalRankThreeMaxima x).1
  let g₂ := tropicalPitmanPairFromMaximum g₁ 0 (tropicalRankThreeMaxima x).2.1
  let g₃ := tropicalPitmanPairFromMaximum g₂ 1 (tropicalRankThreeMaxima x).2.2
  have hm : tropicalRankThreeMaxima x =
      (pitmanRunningMaximum (f 2-f 1) a s,pitmanRunningMaximum (f₁ 1-f₁ 0) a s,
        pitmanRunningMaximum (f₂ 2-f₂ 1) a s) := tropicalRankThreeMaxima_state f a s
  have h₀ (i : ℕ) (hi : i < 3) (v : ℝ) (hv : 0 ≤ v) : g₀ i v = f i (s+v) := by
    change g i v+tropicalRankThreeInputHeight x i = _
    rw [hg i hi v hv,tropicalRankThreeInputHeight_state f a s hi,sub_add_cancel]
  have h₁ (i : ℕ) (hi : i < 3) (v : ℝ) (hv : 0 ≤ v) : g₁ i v = f₁ i (s+v) := by
    change tropicalPitmanPairFromMaximum g₀ 1 (tropicalRankThreeMaxima x).1 i v = _
    rw [hm]
    exact tropicalPitmanPairFromMaximum_cut has hv (by decide) hi h₀
  have h₂ (i : ℕ) (hi : i < 3) (v : ℝ) (hv : 0 ≤ v) : g₂ i v = f₂ i (s+v) := by
    change tropicalPitmanPairFromMaximum g₁ 0 (tropicalRankThreeMaxima x).2.1 i v = _
    rw [hm]
    exact tropicalPitmanPairFromMaximum_cut has hv (by decide) hi h₁
  have h₃ (i : ℕ) (hi : i < 3) (v : ℝ) (hv : 0 ≤ v) : g₃ i v = f₃ i (s+v) := by
    change tropicalPitmanPairFromMaximum g₂ 1 (tropicalRankThreeMaxima x).2.2 i v = _
    rw [hm]
    exact tropicalPitmanPairFromMaximum_cut has hv (by decide) hi h₂
  change TropicalRankThreeState.mk ![g₃ 0 t,g₃ 1 t,g₃ 2 t] ![g₁ 1 t,g₁ 2 t] (g₀ 2 t) =
    TropicalRankThreeState.mk ![f₃ 0 (s+t),f₃ 1 (s+t),f₃ 2 (s+t)] ![f₁ 1 (s+t),f₁ 2 (s+t)] (f 2 (s+t))
  rw [h₃ 0 (by decide) t ht,h₃ 1 (by decide) t ht,h₃ 2 (by decide) t ht,
    h₁ 1 (by decide) t ht,h₁ 2 (by decide) t ht,h₀ 2 (by decide) t ht]

end HalfSpaceKPZ.Polymer
