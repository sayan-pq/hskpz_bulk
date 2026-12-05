module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassage

/-! # Affine space and height rescaling of finite last passage -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- An affine change of time, a positive height factor, a common affine
slope, and arbitrary additive offsets on the individual lines. -/
@[expose] def lineEnsembleAffineRescale (f : ℕ → C(ℝ,ℝ)) (u τ scale b : ℝ) (c : ℕ → ℝ)
    (i : ℕ) : C(ℝ,ℝ) :=
  ⟨fun t ↦ scale*f i (u+τ*t)+b*t+c i,by fun_prop⟩

private theorem sum_affine_clock_differences (k : ℕ) (q : Fin (k+2) → ℝ) :
    (∑ j : Fin (k+1), (q j.succ-q j.castSucc)) = q (Fin.last (k+1))-q 0 := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ j : Fin (k+1), q j.succ)+q 0 =
      (∑ j : Fin (k+1), q j.castSucc)+q (Fin.last (k+1)) := by
    calc
      _ = ∑ j : Fin (k+2), q j := (add_comm _ _).trans (Fin.sum_univ_succ q).symm
      _ = _ := Fin.sum_univ_castSucc q
  linarith only [h]

/-- The common slope contributes only the endpoint increment, while
line-specific height offsets cancel from every path. -/
theorem lineEnsemblePathWeight_affineRescale (f : ℕ → C(ℝ,ℝ)) (u τ scale b : ℝ) (c : ℕ → ℝ)
    (base k : ℕ) (q : Fin (k+2) → ℝ) :
    lineEnsemblePathWeight (lineEnsembleAffineRescale f u τ scale b c) base k q =
      scale*lineEnsemblePathWeight f base k (fun j ↦ u+τ*q j)+b*(q (Fin.last (k+1))-q 0) := by
  rw [← sum_affine_clock_differences]
  simp only [lineEnsemblePathWeight,lineEnsembleAffineRescale,ContinuousMap.coe_mk,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact affine rescaling of last passage, valid throughout the ordered
endpoint domain. -/
theorem lineEnsembleLastPassage_affineRescale (f : ℕ → C(ℝ,ℝ)) (u : ℝ) {τ scale : ℝ}
    (hτ : 0 < τ) (hscale : 0 ≤ scale) (b : ℝ) (c : ℕ → ℝ) (base k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage (lineEnsembleAffineRescale f u τ scale b c) base k s t =
      scale*lineEnsembleLastPassage f base k (u+τ*s) (u+τ*t)+b*(t-s) := by
  let g := lineEnsembleAffineRescale f u τ scale b c
  obtain ⟨p,hp,hP,_⟩ := exists_lineEnsembleLastPassage_maximizer g base k hst
  have hp' : (fun j ↦ u+τ*p j) ∈ lineEnsembleJumpTimes k (u+τ*s) (u+τ*t) :=
    ⟨fun _ _ hij ↦ by linarith only [mul_le_mul_of_nonneg_left (hp.1 hij) hτ.le],
      congrArg (fun z ↦ u+τ*z) hp.2.1,congrArg (fun z ↦ u+τ*z) hp.2.2⟩
  have hU := mul_le_mul_of_nonneg_left (lineEnsemblePathWeight_le_lastPassage f base k hp') hscale
  have hPU := lineEnsemblePathWeight_affineRescale f u τ scale b c base k p
  change lineEnsemblePathWeight g base k p = _ at hPU
  rw [hp.2.1,hp.2.2] at hPU
  have hst' : u+τ*s ≤ u+τ*t := by linarith only [mul_le_mul_of_nonneg_left hst hτ.le]
  obtain ⟨q,hq,hQ,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst'
  let w (j : Fin (k+2)) := (q j-u)/τ
  have hw : w ∈ lineEnsembleJumpTimes k s t := by
    refine ⟨fun _ _ hij ↦ div_le_div_of_nonneg_right (sub_le_sub_right (hq.1 hij) _) hτ.le,?_,?_⟩
    · dsimp [w]
      rw [hq.2.1,add_sub_cancel_left, mul_div_cancel_left₀ _ hτ.ne']
    · dsimp [w]
      rw [hq.2.2,add_sub_cancel_left, mul_div_cancel_left₀ _ hτ.ne']
  have hW := lineEnsemblePathWeight_le_lastPassage g base k hw
  have hQW := lineEnsemblePathWeight_affineRescale f u τ scale b c base k w
  change lineEnsemblePathWeight g base k w = _ at hQW
  have he : (fun j ↦ u+τ*w j) = q := by
    funext j
    unfold w
    rw [mul_div_cancel₀ _ hτ.ne',add_sub_cancel]
  rw [he,hw.2.1,hw.2.2,← hQ] at hQW
  exact le_antisymm (by linarith only [hP,hPU,hU]) (by linarith only [hQW,hW])

/-- Finite last passage uses the line inputs only between its two time endpoints. -/
theorem lineEnsembleLastPassage_congr_on_interval (f g : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    {s t : ℝ} (hst : s ≤ t) (h : ∀ i x, x ∈ Icc s t → f i x = g i x) :
    lineEnsembleLastPassage f base k s t = lineEnsembleLastPassage g base k s t := by
  rw [lineEnsembleLastPassage_eq_sSup f base k hst,lineEnsembleLastPassage_eq_sSup g base k hst]
  congr 1
  apply image_congr
  intro p hp
  have hP (j : Fin (k+2)) : p j ∈ Icc s t :=
    ⟨hp.2.1 ▸ hp.1 (Fin.zero_le _),hp.2.2 ▸ hp.1 (Fin.le_last _)⟩
  unfold lineEnsemblePathWeight
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [h _ _ (hP _),h _ _ (hP _)]

end HalfSpaceKPZ.Polymer
