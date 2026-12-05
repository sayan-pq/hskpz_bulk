module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeWordInsertion
public import HalfSpaceKPZ.Polymer.TropicalRankThreeMemory

/-! # A unit-letter insertion is an actual finite-start tropical sweep -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- The letter arriving at an adjacent Pitman pair moves up exactly when it
was in the lower line and the initial running-maximum constraint is tight. -/
@[expose] def tropicalPitmanLetterDestination (base source : ℕ) (tight : Prop)
    [Decidable tight] : ℕ := if source=base+1 ∧ tight then base else source

/-- Exact finite-start behavior under a unit ramp on one input line.
The gap from the old maximum is either zero or at least one. -/
theorem tropicalPitmanPairFromMaximum_unitLetter
    (f : ℕ → C(ℝ,ℝ)) (v : ℕ → ℝ) (base source : ℕ) (old : ℝ)
    (hf : ∀ i t, t ∈ Icc (0:ℝ) 1 → f i t = v i + (if i=source then t else 0))
    (hgap : v (base+1)-v base = old ∨ v (base+1)-v base+1 ≤ old) :
    ∀ i t, t ∈ Icc (0:ℝ) 1 →
      tropicalPitmanPairFromMaximum f base old i t =
        v i+(if i=base then old else if i=base+1 then -old else 0)+
          (if i=tropicalPitmanLetterDestination base source (v (base+1)-v base=old) then t else 0) := by
  intro i t ht
  let a := v (base+1)-v base
  have ha : a ≤ old := hgap.elim le_of_eq (fun h ↦ by linarith)
  have hab : base ≠ base+1 := by omega
  have hMax : max old (pitmanRunningMaximum (f (base+1)-f base) 0 t) =
      old+(if source=base+1 ∧ a=old then t else 0) := by
    obtain ⟨s,hs,he⟩ := (exists_pitmanRunningMaximum_eq (f (base+1)-f base) ht.1).1
    have htv := (exists_pitmanRunningMaximum_eq (f (base+1)-f base) ht.1).2 t ⟨ht.1,le_rfl⟩
    have hh : (f (base+1)-f base) t ≤ (f (base+1)-f base) s := by simpa only [he] using htv
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans ht.2⟩
    rw [← he,sub_apply,hf _ s hs',hf _ s hs']
    rw [sub_apply,sub_apply,hf _ t ht,hf _ t ht,hf _ s hs',hf _ s hs'] at hh
    by_cases hb : source=base+1
    · have hb' : base+1=source := hb.symm
      have hn : base≠source := hb ▸ hab
      simp only [hb',hn,ite_true,ite_false,add_zero,true_and] at hh ⊢
      by_cases hA : a=old
      · have heq : v source-v base=old := by rw [hb]; exact hA
        simp only [hA,ite_true]
        rw [max_eq_right (by linarith only [heq,hs.1])]
        linarith only [heq,hh,hs.2]
      · simp only [hA,ite_false,add_zero]
        rw [max_eq_left]
        have hslack := hgap.resolve_left hA
        rw [← hb] at hslack
        linarith only [hslack,hs'.2]
    · have hb' : base+1≠source := Ne.symm hb
      simp only [hb,hb',ite_false,add_zero,false_and] at hh ⊢
      rw [max_eq_left]
      split_ifs <;> linarith only [ha,hs.1]
  change f i t+(if i=base then max old (pitmanRunningMaximum (f (base+1)-f base) 0 t)
    else if i=base+1 then -(max old (pitmanRunningMaximum (f (base+1)-f base) 0 t)) else 0) = _
  rw [hf _ t ht,hMax]
  unfold tropicalPitmanLetterDestination
  change _ = v i+(if i=base then old else if i=base+1 then -old else 0)+
    (if i=(if source=base+1 ∧ a=old then base else source) then t else 0)
  split_ifs <;> (try omega) <;> ring

/-- View an integral interlacing array as a finite-start tropical state. -/
@[expose] def RankThreeIntegralArray.toTropicalState (x : RankThreeIntegralArray) : TropicalRankThreeState :=
  ⟨![(x.x₀:ℝ),(x.x₁:ℝ),(x.x₂:ℝ)],![(x.u:ℝ),(x.v:ℝ)],x.w⟩

private theorem integral_gap_or_one_le {a b : ℤ} (hab : a ≤ b) {v old : ℝ}
    (h : v = old+(a:ℝ)-b) : v=old ∨ v+1≤old := by
  by_cases he : a=b
  · left
    rw [he] at h
    linarith only [h]
  · right
    have hd : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b by omega)
    linarith only [h,hd]

private theorem integral_gap_tight_iff {a b : ℤ} {v old : ℝ}
    (h : v = old+(a:ℝ)-b) : v=old ↔ a=b := by
  constructor
  · intro he
    have hab : (a:ℝ)=(b:ℝ) := by linarith only [h,he]
    exact_mod_cast hab
  · intro he
    rw [he] at h
    linarith only [h]

/-- The combinatorial unit-letter update is exactly the finite-start
continuation of the actual three adjacent tropical Pitman maps. -/
theorem tropicalRankThreeUpdate_unitLetter (x : RankThreeIntegralArray) (i : Fin 3)
    (hx : x.Interlaces) (g : ℕ → C(ℝ,ℝ))
    (hg : ∀ j t, t ∈ Icc (0:ℝ) 1 → g j t = (if j=(i:ℕ) then t else 0)) :
    tropicalRankThreeUpdate x.toTropicalState g 1 = (x.insert i).1.toTropicalState := by
  let v₀ := tropicalRankThreeInputHeight x.toTropicalState
  let a : ℝ := (x.w:ℝ)-x.v
  let b : ℝ := (x.u:ℝ)+x.v-x.x₁-x.x₂
  let c : ℝ := (x.v:ℝ)-x.x₂
  let f₀ (j : ℕ) := g j + ContinuousMap.const ℝ (v₀ j)
  let f₁ := tropicalPitmanPairFromMaximum f₀ 1 a
  let f₂ := tropicalPitmanPairFromMaximum f₁ 0 b
  let f₃ := tropicalPitmanPairFromMaximum f₂ 1 c
  let v₁ (j : ℕ) := v₀ j+(if j=1 then a else if j=2 then -a else 0)
  let v₂ (j : ℕ) := v₁ j+(if j=0 then b else if j=1 then -b else 0)
  let v₃ (j : ℕ) := v₂ j+(if j=1 then c else if j=2 then -c else 0)
  let j₁ := tropicalPitmanLetterDestination 1 (i:ℕ) (x.w=x.u)
  let j₂ := tropicalPitmanLetterDestination 0 j₁ (x.u=x.x₀)
  let j₃ := tropicalPitmanLetterDestination 1 j₂ (x.v=x.x₁)
  obtain ⟨hcv,hvb,hbu,hua,hvw,hwu⟩ := hx
  have hA : v₀ 2-v₀ 1 = a+(x.w:ℝ)-x.u := by
    simp [v₀,tropicalRankThreeInputHeight,RankThreeIntegralArray.toTropicalState,a]
    ring
  have hB : v₁ 1-v₁ 0 = b+(x.u:ℝ)-x.x₀ := by
    simp [v₁,v₀,tropicalRankThreeInputHeight,RankThreeIntegralArray.toTropicalState,a,b]
    ring
  have hC : v₂ 2-v₂ 1 = c+(x.v:ℝ)-x.x₁ := by
    simp [v₂,v₁,v₀,tropicalRankThreeInputHeight,RankThreeIntegralArray.toTropicalState,a,b,c]
    ring
  have hf₀ (j t) (ht : t ∈ Icc (0:ℝ) 1) : f₀ j t = v₀ j+(if j=(i:ℕ) then t else 0) := by
    change g j t+v₀ j = _
    rw [hg j t ht,add_comm]
  have hf₁ (j t) (ht : t ∈ Icc (0:ℝ) 1) : f₁ j t = v₁ j+(if j=j₁ then t else 0) := by
    have H := tropicalPitmanPairFromMaximum_unitLetter f₀ v₀ 1 i a hf₀ (integral_gap_or_one_le hwu hA) j t ht
    simpa only [v₁,j₁,integral_gap_tight_iff hA] using H
  have hf₂ (j t) (ht : t ∈ Icc (0:ℝ) 1) : f₂ j t = v₂ j+(if j=j₂ then t else 0) := by
    have H := tropicalPitmanPairFromMaximum_unitLetter f₁ v₁ 0 j₁ b hf₁ (integral_gap_or_one_le hua hB) j t ht
    simpa only [v₂,j₂,integral_gap_tight_iff hB] using H
  have hf₃ (j t) (ht : t ∈ Icc (0:ℝ) 1) : f₃ j t = v₃ j+(if j=j₃ then t else 0) := by
    have H := tropicalPitmanPairFromMaximum_unitLetter f₂ v₂ 1 j₂ c hf₂ (integral_gap_or_one_le hvb hC) j t ht
    simpa only [v₃,j₃,integral_gap_tight_iff hC] using H
  have h₀ : v₃ 0 = (x.x₀:ℝ) := by
    simp [v₃,v₂,v₁,v₀,tropicalRankThreeInputHeight,RankThreeIntegralArray.toTropicalState,a,b,c]
    ring
  have h₁ : v₃ 1 = (x.x₁:ℝ) := by
    simp [v₃,v₂,v₁,v₀,tropicalRankThreeInputHeight,RankThreeIntegralArray.toTropicalState,a,b,c]
    ring
  have h₂ : v₃ 2 = (x.x₂:ℝ) := by
    simp [v₃,v₂,v₁,v₀,tropicalRankThreeInputHeight,RankThreeIntegralArray.toTropicalState,a,b,c]
  have hU : v₁ 1 = (x.u:ℝ) := by
    simp [v₁,v₀,tropicalRankThreeInputHeight,RankThreeIntegralArray.toTropicalState,a]
  have hV : v₁ 2 = (x.v:ℝ) := by
    simp [v₁,v₀,tropicalRankThreeInputHeight,RankThreeIntegralArray.toTropicalState,a]
  have hW : v₀ 2 = (x.w:ℝ) := rfl
  have htime : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  change TropicalRankThreeState.mk ![f₃ 0 1,f₃ 1 1,f₃ 2 1] ![f₁ 1 1,f₁ 2 1] (f₀ 2 1) = _
  rw [hf₃ _ _ htime,hf₃ _ _ htime,hf₃ _ _ htime,hf₁ _ _ htime,hf₁ _ _ htime,hf₀ _ _ htime,
    h₀,h₁,h₂,hU,hV,hW]
  have hA' : x.w=x.u ↔ x.u=x.w := eq_comm
  have hB' : x.u=x.x₀ ↔ x.x₀=x.u := eq_comm
  have hC' : x.v=x.x₁ ↔ x.x₁=x.v := eq_comm
  have hD' : x.w=x.x₀ ↔ x.x₀=x.w := eq_comm
  fin_cases i
  · norm_num [j₁,j₂,j₃,tropicalPitmanLetterDestination,RankThreeIntegralArray.insert,
      RankThreeIntegralArray.toTropicalState]
  · by_cases h : x.x₀=x.u <;>
      norm_num [j₁,j₂,j₃,tropicalPitmanLetterDestination,RankThreeIntegralArray.insert,
        RankThreeIntegralArray.toTropicalState,h,hB']
  · by_cases hw : x.u=x.w
    · by_cases h : x.x₀=x.w <;>
        norm_num [j₁,j₂,j₃,tropicalPitmanLetterDestination,RankThreeIntegralArray.insert,
          RankThreeIntegralArray.toTropicalState,hw,h,hA',hB',hD']
    · by_cases h : x.x₁=x.v <;>
        norm_num [j₁,j₂,j₃,tropicalPitmanLetterDestination,RankThreeIntegralArray.insert,
          RankThreeIntegralArray.toTropicalState,hw,h,hA',hC']

/-- Iterated finite-start word insertion at the integer mesh. -/
@[expose] def RankThreeIntegralArray.readWord (x : RankThreeIntegralArray) (letter : ℕ → Fin 3) :
    ℕ → RankThreeIntegralArray
  | 0 => x
  | k+1 => ((x.readWord letter k).insert (letter k)).1

/-- At every integer grid time the tropical Brownian sweep on
single-letter polygonal inputs equals the iterated integer insertion. -/
theorem tropicalRankThreeState_eq_wordGrid (f : ℕ → C(ℝ,ℝ)) (a : ℝ)
    (x : RankThreeIntegralArray) (hx : x.Interlaces) (letter : ℕ → Fin 3)
    (hstart : tropicalRankThreeState f a a = x.toTropicalState)
    (hstep : ∀ (k j : ℕ) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
      f j (a+k+t)-f j (a+k) = (if j=(letter k:ℕ) then t else 0)) :
    ∀ k : ℕ, tropicalRankThreeState f a (a+k) = (x.readWord letter k).toTropicalState := by
  have hInter (k : ℕ) : (x.readWord letter k).Interlaces := by
    induction k with
    | zero => exact hx
    | succ k ih => exact RankThreeIntegralArray.insert_interlaces _ _ ih
  intro k
  induction k with
  | zero => simpa only [Nat.cast_zero,add_zero,RankThreeIntegralArray.readWord] using hstart
  | succ k ih =>
    let g (j : ℕ) : C(ℝ,ℝ) :=
      (f j).comp ⟨fun t ↦ a+k+t,continuous_const.add continuous_id⟩ - ContinuousMap.const ℝ (f j (a+k))
    have hg (j : ℕ) (v : ℝ) : g j v = f j (a+k+v)-f j (a+k) := rfl
    have hUpdate := tropicalRankThreeUpdate_eq_state f g
      (le_add_of_nonneg_right (Nat.cast_nonneg k)) (zero_le_one : (0:ℝ) ≤ 1) (fun j _ v _ ↦ hg j v)
    rw [ih] at hUpdate
    rw [tropicalRankThreeUpdate_unitLetter _ (letter k) (hInter k) g
      (fun j t ht ↦ (hg j t).trans (hstep k j t ht))] at hUpdate
    simpa only [Nat.cast_succ,← add_assoc,RankThreeIntegralArray.readWord] using hUpdate.symm

end HalfSpaceKPZ.Polymer
