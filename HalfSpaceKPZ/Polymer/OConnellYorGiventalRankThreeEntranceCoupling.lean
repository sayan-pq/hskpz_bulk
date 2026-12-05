module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFiniteCoupling
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteStability
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankSemigroup

/-! # Same-noise comparison for two restarted width-three triangles -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Restart both upper and middle rows from a finite triangle using
three common standard Brownian drivers. -/
@[expose] def oyRankThreeRestartFromTriangle (T : ℝ≥0) (x : Fin 3 → ℝ)
    (y : Fin 2 → ℝ) (z : Fin 1 → ℝ) (p q w : C(ℝ≥0,ℝ)) : (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
  oyGiventalFiniteInsertionEndpoint 1 T x (oyRankTwoFinitePathFromRows (y,z) (p,q),w)

/-- When the upper row is shared, the restarted upper and middle
endpoints are uniformly stable in the two hidden initial rows. -/
theorem oyRankThreeRestartFromTriangle_stability (T : ℝ≥0) (x : Fin 3 → ℝ)
    (y y' : Fin 2 → ℝ) (z z' : Fin 1 → ℝ) (p q w : C(ℝ≥0,ℝ)) :
    dist (oyRankThreeRestartFromTriangle T x y z p q w) (oyRankThreeRestartFromTriangle T x y' z' p q w) ≤
      256*(‖y-y'‖+|z 0-z' 0|) := by
  let b := ‖y-y'‖+|z 0-z' 0|
  have hb : 0 ≤ b := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hy (i : Fin 2) : |y i-y' i| ≤ ‖y-y'‖ := norm_le_pi_norm (y-y') i
  have hc : |brownianTodaRankTwoCenter y-brownianTodaRankTwoCenter y'| ≤ ‖y-y'‖ := by
    apply abs_le.mpr
    unfold brownianTodaRankTwoCenter
    exact ⟨by linarith [(abs_le.mp (hy 0)).1,(abs_le.mp (hy 1)).1],
      by linarith [(abs_le.mp (hy 0)).2,(abs_le.mp (hy 1)).2]⟩
  have hr : |brownianTodaRankTwoRelative y-brownianTodaRankTwoRelative y'| ≤ ‖y-y'‖ := by
    apply abs_le.mpr
    unfold brownianTodaRankTwoRelative
    exact ⟨by linarith [(abs_le.mp (hy 0)).1,(abs_le.mp (hy 1)).2],
      by linarith [(abs_le.mp (hy 0)).2,(abs_le.mp (hy 1)).1]⟩
  have hv : |(z 0-brownianTodaRankTwoCenter y)-(z' 0-brownianTodaRankTwoCenter y')| ≤ b := by
    rw [show (z 0-brownianTodaRankTwoCenter y)-(z' 0-brownianTodaRankTwoCenter y') =
      (z 0-z' 0)-(brownianTodaRankTwoCenter y-brownianTodaRankTwoCenter y') by ring]
    have h := abs_sub_le (z 0-z' 0) 0 (brownianTodaRankTwoCenter y-brownianTodaRankTwoCenter y')
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith
  let S := oyRankTwoFinitePathFromRows (y,z) (p,q)
  let S' := oyRankTwoFinitePathFromRows (y',z') (p,q)
  have hS (i : Fin 2) (t : ℝ) : |S i t-S' i t| ≤ 4*b := by
    have h := oyRankTwoFinitePaths_stability (brownianTodaRankTwoCenter y) (brownianTodaRankTwoCenter y')
      (brownianTodaRankTwoRelative y) (brownianTodaRankTwoRelative y') (z 0-brownianTodaRankTwoCenter y)
      (z' 0-brownianTodaRankTwoCenter y') p q i t
    change |S i t-S' i t| ≤ _ at h
    exact h.trans (by dsimp [b] at *; linarith [abs_nonneg (z 0-z' 0)])
  let W := w.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
  have hU (i : Fin 3) : |oyGiventalFiniteInsertion 2 x S W i T-oyGiventalFiniteInsertion 2 x S' W i T| ≤ 256*b := by
    have h := oyGiventalFiniteInsertion_stability 2 x x S S' W W
      (δ := 0) (β := 4*b) (γ := 0) le_rfl (by linarith) le_rfl
      (fun _ ↦ by rw [sub_self,abs_zero]) (fun i s _ ↦ hS i s)
      (fun s _ ↦ by rw [sub_self,abs_zero]) (t := T) ⟨T.property,le_rfl⟩ i
    convert h using 1
    ring
  change dist (oyGiventalFiniteInsertionEndpoint 1 T x (S,w))
    (oyGiventalFiniteInsertionEndpoint 1 T x (S',w)) ≤ 256*b
  rw [dist_eq_norm,Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by linarith [hb])).mpr
    intro i
    exact hU i
  · apply (pi_norm_le_iff_of_nonneg (by linarith [hb])).mpr
    intro i
    exact (hS i T).trans (by linarith)

end HalfSpaceKPZ.Polymer
