import AggarwalHuang.DysonPhaseAscentEnds
import AggarwalHuang.DysonPhaseFarInjectivity

/-!
# Distinct global ascent branches have opposite real ends

Each continuous ascent branch leaves to one real infinity. Two distinct
lifts of the same phase coordinate cannot leave through the same far
half-plane, where the actual phase is injective. Hence one branch ends
on the left and the other on the right.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dyson_distinct_ascent_branches_have_opposite_ends {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (offset : ℂ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWP : ∀ q,finiteDysonPhase t E x (W q)=offset+(q.val:ℂ))
    (hZP : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ))
    (hDistinct : ∀ q,W q ≠ Z q) :
    (Tendsto (fun q => (W q).re) atTop atTop ∧ Tendsto (fun q => (Z q).re) atTop atBot) ∨
      (Tendsto (fun q => (W q).re) atTop atBot ∧ Tendsto (fun q => (Z q).re) atTop atTop) := by
  let R := (∑ i,|x i|)+|E|
  have hx (i : Fin n) : |x i| ≤ R :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (abs_nonneg E))
  have hE : |E| ≤ R := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hRightImpossible
      (hW : Tendsto (fun q => (W q).re) atTop atTop)
      (hZ : Tendsto (fun q => (Z q).re) atTop atTop) : False := by
    obtain ⟨q,hqW,hqZ⟩ := ((hW.eventually_ge_atTop (R+2)).and (hZ.eventually_ge_atTop (R+2))).exists
    have hw : 0 < (W q).im ∧ R+1 < (W q).re := ⟨hWUpper q,by linarith only [hqW]⟩
    have hz : 0 < (Z q).im ∧ R+1 < (Z q).re := ⟨hZUpper q,by linarith only [hqZ]⟩
    exact hDistinct q (injectiveOn_finiteDysonPhase_far_right x ht hx hE hw hz
      ((hWP q).trans (hZP q).symm))
  have hLeftImpossible
      (hW : Tendsto (fun q => (W q).re) atTop atBot)
      (hZ : Tendsto (fun q => (Z q).re) atTop atBot) : False := by
    obtain ⟨q,hqW,hqZ⟩ := (((tendsto_atBot.mp hW) (-R-2)).and ((tendsto_atBot.mp hZ) (-R-2))).exists
    have hw : 0 < (W q).im ∧ (W q).re < -R-1 := ⟨hWUpper q,by linarith only [hqW]⟩
    have hz : 0 < (Z q).im ∧ (Z q).re < -R-1 := ⟨hZUpper q,by linarith only [hqZ]⟩
    exact hDistinct q (injectiveOn_finiteDysonPhase_far_left x ht hx hE hw hz
      ((hWP q).trans (hZP q).symm))
  rcases tendsto_re_shifted_ascent_atTop_or_atBot x ht E offset W hWUpper hWP with hW|hW
  · rcases tendsto_re_shifted_ascent_atTop_or_atBot x ht E offset Z hZUpper hZP with hZ|hZ
    · exact False.elim (hRightImpossible hW hZ)
    · exact Or.inl ⟨hW,hZ⟩
  · rcases tendsto_re_shifted_ascent_atTop_or_atBot x ht E offset Z hZUpper hZP with hZ|hZ
    · exact Or.inr ⟨hW,hZ⟩
    · exact False.elim (hLeftImpossible hW hZ)

end
end AggarwalHuang
