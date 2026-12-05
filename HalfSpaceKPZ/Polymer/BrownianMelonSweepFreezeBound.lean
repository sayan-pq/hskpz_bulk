module

public import HalfSpaceKPZ.Polymer.BrownianMelonTopIncrementTail
public import HalfSpaceKPZ.Polymer.BrownianMelonSweepGapFreeze
import HalfSpaceKPZ.Probability.GaussianMoment

/-! # A quantitative bound for a frozen Brownian sweep step -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A final sweep step frozen across a deterministic positive interval
forces either a small Dyson top increment or a large incoming increment. -/
theorem measure_brownianMelonDriver_lastSweepStep_frozen_le (j : ℕ)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) {D : ℝ} (hD : 0 < D)
    (hScale : ((j:ℝ)+1)*((t:ℝ)-(s:ℝ)) ≤ 4*D^2) :
    let Δ := (t:ℝ)-(s:ℝ)
    let b := ((j:ℝ)+1)*Δ/(8*D)
    let top := Fin.last (j+1)
    brownianMelonDriverLaw {p |
      let g := lineEnsembleTropicalPitmanSequence (brownianMelonDriverLines p) 0
        (lineEnsembleTropicalSweepOrder 1 j)
      brownianMelonDriverTimeRow (j+1) t p top-brownianMelonDriverTimeRow (j+1) t p 0 ≤ D ∧
        pitmanRunningMaximum (g 1-g 0) 0 (t:ℝ) = pitmanRunningMaximum (g 1-g 0) 0 (s:ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(((j:ℝ)+1)^2*Δ/(16*D^2))))+
        ENNReal.ofReal (Δ^2*gaussianFourthMoment/b^4) := by
  intro Δ b top
  let μ := brownianMelonDriverLaw
  let P (p : ℕ → C(ℝ≥0,ℝ)) (u : ℝ≥0) := brownianMelonDriverTimeRow (j+1) u p top
  let F := {p | P p t-brownianMelonDriverTimeRow (j+1) t p 0 ≤ D ∧ P p t-P p s ≤ b}
  let G := {p : ℕ → C(ℝ≥0,ℝ) | b ≤ |p 0 t-p 0 s|}
  have hΔ : 0 < Δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hb : 0 < b := by unfold b; positivity
  have hF := measure_brownianMelonDriver_topIncrement_small_le (j+1) hs hst hD
    (by simpa only [Nat.cast_add,Nat.cast_one] using hScale)
  rw [Nat.cast_add,Nat.cast_one] at hF
  have hi : HasLaw (fun p : ℕ → C(ℝ≥0,ℝ) ↦ p 0) brownianPathLaw μ :=
    ⟨(measurable_pi_apply 0).aemeasurable,Measure.infinitePi_map_eval (fun _ : ℕ ↦ brownianPathLaw) 0⟩
  have hj := (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw_sub t s).comp hi
  have hG := measure_abs_ge_of_hasLaw_gaussianReal hj hb
  rw [coe_nnDist,Real.dist_eq] at hG
  change μ G ≤ ENNReal.ofReal (|Δ|^2*gaussianFourthMoment/b^4) at hG
  rw [abs_of_nonneg hΔ.le] at hG
  refine (measure_mono (t := F ∪ G) ?_).trans ((measure_union_le _ _).trans (add_le_add hF hG))
  intro p hp
  obtain ⟨hDiam,hFrozen⟩ := hp
  have hLP := (pitmanRunningMaximum_lineEnsembleTropicalSweep_frozen_iff
    (brownianMelonDriverLines p) 0 j s.coe_nonneg (NNReal.coe_le_coe.mpr hst.le)).mp hFrozen
  have hTop (u : ℝ≥0) : P p u = lineEnsembleLastPassage (brownianMelonDriverLines p) 0 (j+1) 0 (u:ℝ)+
      brownianMelonDriverLines p (j+1) 0 := by
    unfold P brownianMelonDriverTimeRow top
    simp only [Fin.rev_last,Fin.val_zero]
    simpa only [Nat.zero_add] using
      lineEnsembleTropicalMelon_top (brownianMelonDriverLines p) 0 (j+1) u.coe_nonneg
  have hInc : P p t-P p s = p 0 t-p 0 s := by
    rw [hTop t,hTop s,add_sub_add_right_eq_sub,hLP]
    simp only [brownianMelonDriverLines,ContinuousMap.coe_mk,Real.toNNReal_coe]
  by_cases h : P p t-P p s ≤ b
  · exact Or.inl ⟨hDiam,h⟩
  · right
    change b ≤ |p 0 t-p 0 s|
    rw [← hInc]
    exact (lt_of_not_ge h).le.trans (le_abs_self _)

end HalfSpaceKPZ.Polymer
