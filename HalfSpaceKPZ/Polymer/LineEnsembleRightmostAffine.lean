module

public import HalfSpaceKPZ.Polymer.LineEnsembleAffineRescaling
public import HalfSpaceKPZ.Polymer.LineEnsembleRightmostGeodesic

/-! # Affine transport of the entire rightmost maximizing path -/

noncomputable section
public section

namespace HalfSpaceKPZ.Polymer

/-- Positive affine changes of time and height carry the rightmost optimal
clocks to the rightmost optimal clocks in the original coordinates. -/
theorem rightmostLineEnsembleGeodesic_affineRescale (f : ℕ → C(ℝ,ℝ))
    (u : ℝ) {τ scale : ℝ} (hτ : 0 < τ) (hscale : 0 < scale)
    (b : ℝ) (c : ℕ → ℝ) (base k : ℕ) {s t : ℝ} (hst : s ≤ t)
    (hst' : u+τ*s ≤ u+τ*t) (j : Fin (k+2)) :
    u+τ*rightmostLineEnsembleGeodesic (lineEnsembleAffineRescale f u τ scale b c)
      base k hst j = rightmostLineEnsembleGeodesic f base k hst' j := by
  let g := lineEnsembleAffineRescale f u τ scale b c
  let p := rightmostLineEnsembleGeodesic g base k hst
  let q := rightmostLineEnsembleGeodesic f base k hst'
  have hp := (isGreatest_rightmostLineEnsembleGeodesic g base k hst).1
  have hq := (isGreatest_rightmostLineEnsembleGeodesic f base k hst').1
  change p ∈ lineEnsembleGeodesicSet g base k s t at hp
  change q ∈ lineEnsembleGeodesicSet f base k (u+τ*s) (u+τ*t) at hq
  let P (i : Fin (k+2)) := u+τ*p i
  have hP : P ∈ lineEnsembleJumpTimes k (u+τ*s) (u+τ*t) :=
    ⟨fun _ _ hij ↦ add_le_add (le_refl u) (mul_le_mul_of_nonneg_left (hp.1.1 hij) hτ.le),
      congrArg (fun z ↦ u+τ*z) hp.1.2.1,congrArg (fun z ↦ u+τ*z) hp.1.2.2⟩
  have hF := lineEnsembleLastPassage_affineRescale f u hτ hscale.le b c base k hst
  change lineEnsembleLastPassage g base k s t = _ at hF
  have hPw := lineEnsemblePathWeight_affineRescale f u τ scale b c base k p
  change lineEnsemblePathWeight g base k p =
    scale*lineEnsemblePathWeight f base k P+b*(p (Fin.last (k+1))-p 0) at hPw
  have hPw' := hF.symm.trans (hp.2.trans hPw)
  rw [hp.1.2.1,hp.1.2.2] at hPw'
  have hPG : P ∈ lineEnsembleGeodesicSet f base k (u+τ*s) (u+τ*t) := by
    refine ⟨hP,?_⟩
    exact mul_left_cancel₀ hscale.ne' (add_right_cancel hPw')
  let Q (i : Fin (k+2)) := (q i-u)/τ
  have hQ : Q ∈ lineEnsembleJumpTimes k s t := by
    refine ⟨fun _ _ hij ↦ div_le_div_of_nonneg_right (sub_le_sub_right (hq.1.1 hij) _) hτ.le,?_,?_⟩
    · dsimp [Q]
      rw [hq.1.2.1,add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
    · dsimp [Q]
      rw [hq.1.2.2,add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hQp : (fun i ↦ u+τ*Q i) = q := by
    funext i
    unfold Q
    rw [mul_div_cancel₀ _ hτ.ne',add_sub_cancel]
  have hQG : Q ∈ lineEnsembleGeodesicSet g base k s t := by
    refine ⟨hQ,?_⟩
    change _ = lineEnsemblePathWeight (lineEnsembleAffineRescale f u τ scale b c) base k Q
    rw [lineEnsemblePathWeight_affineRescale,hQp,hQ.2.1,hQ.2.2,← hq.2]
    exact hF
  have hLe := (isGreatest_rightmostLineEnsembleGeodesic f base k hst').2 hPG j
  have hGe := (isGreatest_rightmostLineEnsembleGeodesic g base k hst).2 hQG j
  change P j = q j
  refine le_antisymm hLe ?_
  have h := mul_le_mul_of_nonneg_left hGe hτ.le
  change τ*Q j ≤ τ*p j at h
  have hqj := congrFun hQp j
  exact hqj ▸ add_le_add (le_refl u) h

end HalfSpaceKPZ.Polymer
