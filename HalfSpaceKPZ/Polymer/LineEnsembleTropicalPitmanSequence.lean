module

public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalPitman

/-! # Last passage is unchanged by a finite sequence of tropical Pitman transforms -/

noncomputable section

public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- A finite last-passage value depends only on the active lines. -/
theorem lineEnsembleLastPassage_congr_active_lines (f g : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (h : ∀ n, base ≤ n → n ≤ base+k → f n = g n) (s t : ℝ) :
    lineEnsembleLastPassage f base k s t = lineEnsembleLastPassage g base k s t := by
  unfold lineEnsembleLastPassage
  congr 1
  apply image_congr
  intro u _
  unfold lineEnsemblePathWeight
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h₀ : base ≤ base+(k-j.val) := Nat.le_add_right _ _
  have h₁ : base+(k-j.val) ≤ base+k := by omega
  rw [h _ h₀ h₁]

/-- An adjacent Pitman transform preserves a last-passage interval that
includes both transformed lines, with arbitrary other lines above and below. -/
theorem lineEnsembleLastPassage_tropicalPitmanPair (f : ℕ → C(ℝ,ℝ)) (base j m : ℕ)
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    lineEnsembleLastPassage (lineEnsembleTropicalPitmanPair f (base+j) a) base (j+1+m) s t =
      lineEnsembleLastPassage f base (j+1+m) s t := by
  let g := lineEnsembleTropicalPitmanPair f (base+j) a
  change lineEnsembleLastPassage g base (j+1+m) s t = _
  induction m generalizing s t with
  | zero =>
    rcases j with _ | j
    · exact lineEnsembleLastPassage_one_tropicalPitmanPair f base has hst
    · let b := base+(j+1)
      have hF : ∀ s t : ℝ, a ≤ s → s ≤ t →
          lineEnsembleLastPassage g b 1 s t = lineEnsembleLastPassage f b 1 s t :=
        fun s t has hst ↦ lineEnsembleLastPassage_one_tropicalPitmanPair f b has hst
      have hG : ∀ s t : ℝ, lineEnsembleLastPassage g base j s t =
          lineEnsembleLastPassage f base j s t := by
        intro s t
        apply lineEnsembleLastPassage_congr_active_lines
        intro n _ hn
        apply lineEnsembleTropicalPitmanPair_off
        all_goals omega
      obtain ⟨⟨u,hu,heU⟩,hUb⟩ := lineEnsembleLastPassage_lineCut g base j 1 hst
      obtain ⟨⟨v,hv,heV⟩,hVb⟩ := lineEnsembleLastPassage_lineCut f base j 1 hst
      change lineEnsembleLastPassage g base (j+1+1) s t =
        lineEnsembleLastPassage f base (j+1+1) s t
      rw [hF s u has hu.1,hG] at heU
      have hW := hUb v hv
      rw [hF s v has hv.1,hG] at hW
      exact le_antisymm (heU.trans_le (hVb u hu)) (heV.trans_le hW)
  | succ m ih =>
    rw [show j+1+(m+1) = j+1+m+1 by omega,
      lineEnsembleLastPassage_succ_eq_sSup g base (j+1+m) hst,
      lineEnsembleLastPassage_succ_eq_sSup f base (j+1+m) hst]
    congr 1
    apply image_congr
    intro v hv
    have hLine : g (base+(j+1+m+1)) = f (base+(j+1+m+1)) := by
      apply lineEnsembleTropicalPitmanPair_off
      all_goals omega
    rw [hLine,ih (has.trans hv.1) hv.2]

/-- Compose the tropical Pitman transforms in the given finite order. -/
@[expose] def lineEnsembleTropicalPitmanSequence (f : ℕ → C(ℝ,ℝ)) (a : ℝ)
    (order : List ℕ) : ℕ → C(ℝ,ℝ) :=
  order.foldl (fun g b ↦ lineEnsembleTropicalPitmanPair g b a) f

/-- Every finite adjacent transform schedule supported on the active lines
preserves the bottom-to-top last-passage value. -/
theorem lineEnsembleLastPassage_tropicalPitmanSequence (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (order : List ℕ) (hOrder : ∀ b ∈ order, base ≤ b ∧ b < base+k)
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    lineEnsembleLastPassage (lineEnsembleTropicalPitmanSequence f a order) base k s t =
      lineEnsembleLastPassage f base k s t := by
  induction order generalizing f with
  | nil => rfl
  | cons b order ih =>
    rw [show lineEnsembleTropicalPitmanSequence f a (b::order) =
        lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair f b a) a order by rfl,
      ih _ (fun c hc ↦ hOrder c (List.mem_cons_of_mem _ hc))]
    obtain ⟨hb,hk⟩ := hOrder b List.mem_cons_self
    let j := b-base
    let m := k-(j+1)
    have hB : b = base+j := by unfold j; omega
    have hK : k = j+1+m := by unfold j m; omega
    rw [hB,hK]
    exact lineEnsembleLastPassage_tropicalPitmanPair f base j m has hst

end HalfSpaceKPZ.Polymer
