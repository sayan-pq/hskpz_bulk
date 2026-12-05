module

public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalPitmanSequence

/-! # The finite triangular tropical melon and its top curve -/

noncomputable section

public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- Move up a block of `k+1` lines, applying each adjacent transform once. -/
@[expose] def lineEnsembleTropicalSweepOrder (base : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => lineEnsembleTropicalSweepOrder (base+1) k ++ [base]

/-- All pairs in a descending sweep belong to its active block. -/
theorem mem_lineEnsembleTropicalSweepOrder (base k b : ℕ)
    (hb : b ∈ lineEnsembleTropicalSweepOrder base k) : base ≤ b ∧ b < base+k := by
  induction k generalizing base with
  | zero => simp [lineEnsembleTropicalSweepOrder] at hb
  | succ k ih =>
    rw [lineEnsembleTropicalSweepOrder,List.mem_append,List.mem_singleton] at hb
    rcases hb with hb | rfl
    · obtain ⟨h₀,h₁⟩ := ih (base+1) hb
      exact ⟨by omega,by omega⟩
    · exact ⟨le_rfl,by omega⟩

private theorem lineEnsembleTropicalPitmanSequence_off (f : ℕ → C(ℝ,ℝ)) (a : ℝ)
    (order : List ℕ) (n : ℕ) (h : ∀ b ∈ order, n ≠ b ∧ n ≠ b+1) :
    lineEnsembleTropicalPitmanSequence f a order n = f n := by
  induction order generalizing f with
  | nil => rfl
  | cons b order ih =>
    change lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair f b a) a order n = f n
    rw [ih _ (fun i hi ↦ h i (List.mem_cons_of_mem _ hi))]
    exact lineEnsembleTropicalPitmanPair_off f a (h b List.mem_cons_self).1 (h b List.mem_cons_self).2

/-- Concatenating schedules composes their tropical transformations. -/
theorem lineEnsembleTropicalPitmanSequence_append (f : ℕ → C(ℝ,ℝ)) (a : ℝ)
    (xs ys : List ℕ) : lineEnsembleTropicalPitmanSequence f a (xs++ys) =
      lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanSequence f a xs) a ys := by
  simp only [lineEnsembleTropicalPitmanSequence,List.foldl_append]

/-- The first sweep computes the bottom-to-top last passage on its top
line, up to the initial value of the starting line. -/
theorem lineEnsembleTropicalSweep_top (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) {a t : ℝ}
    (hat : a ≤ t) :
    lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder base k) base t =
      lineEnsembleLastPassage f base k a t+f (base+k) a := by
  induction k generalizing base t with
  | zero =>
    change f base t = lineEnsembleLastPassage f base 0 a t+f base a
    rw [lineEnsembleLastPassage_zero f base hat,sub_add_cancel]
  | succ k ih =>
    let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (base+1) k)
    rw [lineEnsembleTropicalSweepOrder,lineEnsembleTropicalPitmanSequence_append]
    change lineEnsembleTropicalPitmanPair g base a base t = _
    have hTop : g base = f base := by
      apply lineEnsembleTropicalPitmanSequence_off
      intro b hb
      have h := (mem_lineEnsembleTropicalSweepOrder (base+1) k b hb).1
      exact ⟨by omega,by omega⟩
    let d : C(ℝ,ℝ) := g (base+1)-g base
    simp only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk]
    change g base t+pitmanRunningMaximum d a t = _
    obtain ⟨⟨x,hx,hx'⟩,hX⟩ := exists_pitmanRunningMaximum_eq d hat
    obtain ⟨⟨y,hy,hy'⟩,hY⟩ := lineEnsembleLastPassage_lineCut f base 0 k hat
    have hForm (u : ℝ) (hu : u ∈ Icc a t) :
        d u = lineEnsembleLastPassage f (base+1) k a u+f (base+(k+1)) a-f base u := by
      change g (base+1) u-g base u = _
      rw [hTop,show g (base+1) u = _ from ih (base+1) hu.1]
      rw [show base+1+k = base+(k+1) by omega]
    rw [hTop,← hx',hForm x hx]
    have hL := hX y hy
    rw [← hx',hForm y hy,hForm x hx] at hL
    have hU := hY x hx
    rw [lineEnsembleLastPassage_zero f base hx.2] at hU
    rw [lineEnsembleLastPassage_zero f base hy.2] at hy'
    simp only [zero_add,Nat.add_comm 1 k] at hU hy'
    linarith only [hL,hU,hy']

/-- The triangular melon schedule sweeps the whole block, then applies the
same construction to the block below its top line. -/
@[expose] def lineEnsembleTropicalMelonOrder (base : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => lineEnsembleTropicalSweepOrder base (k+1) ++ lineEnsembleTropicalMelonOrder (base+1) k

/-- All pairs in a melon schedule belong to its active block. -/
theorem mem_lineEnsembleTropicalMelonOrder (base k b : ℕ)
    (hb : b ∈ lineEnsembleTropicalMelonOrder base k) : base ≤ b ∧ b < base+k := by
  induction k generalizing base with
  | zero => simp [lineEnsembleTropicalMelonOrder] at hb
  | succ k ih =>
    rw [lineEnsembleTropicalMelonOrder,List.mem_append] at hb
    rcases hb with hb | hb
    · exact mem_lineEnsembleTropicalSweepOrder base (k+1) b hb
    · obtain ⟨h₀,h₁⟩ := ih (base+1) hb
      exact ⟨by omega,by omega⟩

/-- The triangular tropical melon of a finite block. -/
@[expose] def lineEnsembleTropicalMelon (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (a : ℝ) : ℕ → C(ℝ,ℝ) :=
  lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalMelonOrder base k)

/-- Every bottom-to-top last passage within the chronological domain is
unchanged by applying the triangular melon to its active block. -/
theorem lineEnsembleLastPassage_tropicalMelon (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    lineEnsembleLastPassage (lineEnsembleTropicalMelon f base k a) base k s t =
      lineEnsembleLastPassage f base k s t :=
  lineEnsembleLastPassage_tropicalPitmanSequence f base k _
    (mem_lineEnsembleTropicalMelonOrder base k) has hst

/-- The top line of the triangular melon is the original last-passage
value from its fixed initial point, including the exact additive offset. -/
theorem lineEnsembleTropicalMelon_top (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) {a t : ℝ}
    (hat : a ≤ t) :
    lineEnsembleTropicalMelon f base k a base t =
      lineEnsembleLastPassage f base k a t+f (base+k) a := by
  cases k with
  | zero => exact lineEnsembleTropicalSweep_top f base 0 hat
  | succ k =>
    unfold lineEnsembleTropicalMelon
    rw [lineEnsembleTropicalMelonOrder,lineEnsembleTropicalPitmanSequence_append]
    have hOff : ∀ b ∈ lineEnsembleTropicalMelonOrder (base+1) k, base ≠ b ∧ base ≠ b+1 := by
      intro b hb
      have h := (mem_lineEnsembleTropicalMelonOrder (base+1) k b hb).1
      exact ⟨by omega,by omega⟩
    rw [lineEnsembleTropicalPitmanSequence_off _ _ _ _ hOff]
    exact lineEnsembleTropicalSweep_top f base (k+1) hat

end HalfSpaceKPZ.Polymer
