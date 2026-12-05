module

public import HalfSpaceKPZ.Polymer.LineEnsembleGeodesicSplice

/-! # Two-sided mixed-depth geodesic comparison -/

public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- If the deeper optimizing path enters the common block later and
finishes earlier, it crosses the shallower optimizing path. The suffix
swap gives the reverse endpoint increment comparison. -/
theorem lineEnsembleLastPassage_increment_ge_of_ordered_entrance
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s r y z : ℝ} {p : Fin (k+l+2) → ℝ}
    {q : Fin (k+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes (k+l) s y)
    (hq : q ∈ lineEnsembleJumpTimes k r z)
    (hpMax : lineEnsembleLastPassage f base (k+l) s y = lineEnsemblePathWeight f base (k+l) p)
    (hqMax : lineEnsembleLastPassage f base k r z = lineEnsemblePathWeight f base k q)
    (hEntry : r ≤ p ⟨l,by omega⟩) (hyz : y ≤ z) :
    lineEnsembleLastPassage f base k r z-lineEnsembleLastPassage f base k r y ≤
      lineEnsembleLastPassage f base (k+l) s z-lineEnsembleLastPassage f base (k+l) s y := by
  let w (i : Fin (k+2)) := p ⟨l+i.val,by omega⟩
  have hw : Monotone w := fun a b hab ↦ hp.1 (show (⟨l+a.val,by omega⟩ : Fin (k+l+2)) ≤
    ⟨l+b.val,by omega⟩ from by change l+a.val ≤ l+b.val; omega)
  have hStart : q 0 ≤ w 0 := hq.2.1 ▸ hEntry
  have hEnd : w (Fin.last (k+1)) ≤ q (Fin.last (k+1)) := by
    have he : (⟨l+(Fin.last (k+1)).val,by omega⟩ : Fin (k+l+2)) = Fin.last (k+l+1) := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    unfold w
    rw [he,hp.2.2,hq.2.2]
    exact hyz
  obtain ⟨j,u,hQ,hP⟩ := lineEnsembleJumpTimes_exists_shared_point hw hStart hEnd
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
  have hY : u ≤ y := hP.2.trans (hp.2.2 ▸ hp.1 (Fin.le_last _))
  have hZ : u ≤ z := hY.trans hyz
  have hL := lineEnsembleLastPassage_through_point_le f base b j.val hR hY
  have hU := lineEnsembleLastPassage_through_point_le f base b (l+j.val) hS hZ
  rw [show b+j.val = k by unfold b; omega] at hL
  rw [show b+(l+j.val) = k+l by unfold b; omega] at hU
  linarith only [hP',hQ',hL,hU]

/-- Bracketing the actual entrance times of the two deeper geodesics
between two starts on a fixed line gives both endpoint increment bounds. -/
theorem lineEnsembleLastPassage_increment_between_entrance_brackets
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {s r₁ r₂ y z : ℝ}
    {p₁ p₂ : Fin (k+l+2) → ℝ}
    (h₁ : p₁ ∈ lineEnsembleJumpTimes (k+l) s y)
    (h₂ : p₂ ∈ lineEnsembleJumpTimes (k+l) s z)
    (hm₁ : lineEnsembleLastPassage f base (k+l) s y = lineEnsemblePathWeight f base (k+l) p₁)
    (hm₂ : lineEnsembleLastPassage f base (k+l) s z = lineEnsemblePathWeight f base (k+l) p₂)
    (hIn₁ : r₁ ≤ p₁ ⟨l,by omega⟩) (hIn₂ : p₂ ⟨l,by omega⟩ ≤ r₂)
    (hr₂ : r₂ ≤ y) (hyz : y ≤ z) :
    lineEnsembleLastPassage f base k r₁ z-lineEnsembleLastPassage f base k r₁ y ≤
      lineEnsembleLastPassage f base (k+l) s z-lineEnsembleLastPassage f base (k+l) s y ∧
    lineEnsembleLastPassage f base (k+l) s z-lineEnsembleLastPassage f base (k+l) s y ≤
      lineEnsembleLastPassage f base k r₂ z-lineEnsembleLastPassage f base k r₂ y := by
  have hr₁ : r₁ ≤ y := hIn₁.trans (h₁.2.2 ▸ h₁.1 (Fin.le_last _))
  obtain ⟨q₁,hq₁,hq₁m,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k (hr₁.trans hyz)
  obtain ⟨q₂,hq₂,hq₂m,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hr₂
  exact ⟨lineEnsembleLastPassage_increment_ge_of_ordered_entrance f base k l h₁ hq₁ hm₁ hq₁m hIn₁ hyz,
    lineEnsembleLastPassage_increment_le_of_ordered_entrance f base k l h₂ hq₂ hm₂ hq₂m hIn₂ hyz⟩

end HalfSpaceKPZ.Polymer
