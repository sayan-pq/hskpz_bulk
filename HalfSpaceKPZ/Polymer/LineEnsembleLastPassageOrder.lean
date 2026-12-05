module

public import HalfSpaceKPZ.Polymer.AirySheetLastPassage
import Mathlib.Tactic.LinearCombination

/-! # Ordered two-path comparison for continuous line ensembles -/

public section

open Filter Set

namespace HalfSpaceKPZ.Polymer

/-- Sorting two jump-time vectors coordinatewise preserves their total weight. -/
theorem lineEnsemblePathWeight_min_add_max (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (u v : Fin (k+2) → ℝ) :
    lineEnsemblePathWeight f base k (fun i ↦ min (u i) (v i)) +
      lineEnsemblePathWeight f base k (fun i ↦ max (u i) (v i)) =
      lineEnsemblePathWeight f base k u + lineEnsemblePathWeight f base k v := by
  unfold lineEnsemblePathWeight
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let g := f (base+(k-j.val))
  have h (i : Fin (k+2)) : g (min (u i) (v i)) + g (max (u i) (v i)) = g (u i)+g (v i) := by
    rcases le_total (u i) (v i) with hi | hi
    · rw [min_eq_left hi,max_eq_right hi]
    · rw [min_eq_right hi,max_eq_left hi,add_comm]
  change g (min (u j.succ) (v j.succ))-g (min (u j.castSucc) (v j.castSucc)) +
    (g (max (u j.succ) (v j.succ))-g (max (u j.castSucc) (v j.castSucc))) =
    g (u j.succ)-g (u j.castSucc)+(g (v j.succ)-g (v j.castSucc))
  linear_combination h j.succ-h j.castSucc

/-- The sum of two last-passage values is larger for ordered endpoints
than for crossed endpoints on the same pair of lines. -/
theorem lineEnsembleLastPassage_add_le_ordered (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂) (hst : s₂ ≤ t₁) (ht : t₁ ≤ t₂) :
    lineEnsembleLastPassage f base k s₁ t₂ + lineEnsembleLastPassage f base k s₂ t₁ ≤
      lineEnsembleLastPassage f base k s₁ t₁ + lineEnsembleLastPassage f base k s₂ t₂ := by
  obtain ⟨u,hu,huW,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k (hs.trans (hst.trans ht))
  obtain ⟨v,hv,hvW,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst
  have hl : (fun i ↦ min (u i) (v i)) ∈ lineEnsembleJumpTimes k s₁ t₁ :=
    ⟨fun i j hij ↦ min_le_min (hu.1 hij) (hv.1 hij),by simp only [hu.2.1,hv.2.1,min_eq_left hs],
      by simp only [hu.2.2,hv.2.2,min_eq_right ht]⟩
  have hr : (fun i ↦ max (u i) (v i)) ∈ lineEnsembleJumpTimes k s₂ t₂ :=
    ⟨fun i j hij ↦ max_le_max (hu.1 hij) (hv.1 hij),by simp only [hu.2.1,hv.2.1,max_eq_right hs],
      by simp only [hu.2.2,hv.2.2,max_eq_left ht]⟩
  rw [huW,hvW,← lineEnsemblePathWeight_min_add_max]
  exact add_le_add (lineEnsemblePathWeight_le_lastPassage f base k hl)
    (lineEnsemblePathWeight_le_lastPassage f base k hr)

end HalfSpaceKPZ.Polymer
