import SixVertexJams.TangentRate
import SixVertexJams.FreePathAction

/-!
# Excess action between two tangent contacts

The arctic graph action has an exact primitive in the tilt parameter.
The two affine segments have constant speeds, and their action difference
from the graph is the tangent rate.
-/

namespace SixVertexJams.Probe

open Set Filter Spectral MeasureTheory
open scoped Topology Interval

noncomputable section

/-- The antiderivative in tilt coordinates used in Proposition 4.4. -/
def arcticActionPrimitive (P : Parameters) (u : ℝ) : ℝ :=
  curveHeightAtTilt P u * freePathAction P.weights (stepMean P.weights u) -
    (u * secantMeanAtTilt P u - boundaryFreeEnergyForRegime P u)

private theorem hasDerivAt_arcticActionPrimitive (P : Parameters) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (arcticActionPrimitive P)
      (deriv (curveHeightAtTilt P) u * freePathAction P.weights (stepMean P.weights u)) u := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hv : 0 < stepMean P.weights u := by
    rw [stepMean_eq_rowSlope]
    exact rowSlope_pos hq hu
  obtain ⟨Y', _, hY, _⟩ := curveAtTilt_derivatives P hu
  have hT := hasDerivAt_stepMean P.weights hu
  have hA := (hasDerivAt_freePathAction P.weights hv).comp u hT
  rw [freePathTilt_stepMean P.weights hu] at hA
  have hS := hasDerivAt_secantMeanAtTilt P hu
  have hF := hasDerivAt_boundaryFreeEnergyForRegime P hu
  have hd := (hY.fun_mul hA).sub (((hasDerivAt_id' u).fun_mul hS).sub hF)
  have hcurve := arcticHeight_mul_variance (F₂ := secantMeanDerivativeAtTilt P) hq hu
  rw [← curveHeightAtTilt_eq_arcticHeight P hu] at hcurve
  rw [hY.deriv]
  convert hd using 1
  change Y' * freePathAction P.weights (stepMean P.weights u) = _
  simp only [Function.comp_apply]
  linear_combination -u * hcurve

/-- The action of the arctic graph on a compact height interval is the
difference of the explicit primitive at the two tilts. -/
theorem arcticGraph_action_eq_primitive (P : Parameters) {l h : ℝ}
    (hl : 0 < l) (hlh : l ≤ h) :
    (∫ y in curveHeightAtTilt P l..curveHeightAtTilt P h,
      freePathAction P.weights (deriv (arcticGraph P) y)) =
      arcticActionPrimitive P h - arcticActionPrimitive P l := by
  have hh := hl.trans_le hlh
  let a := curveHeightAtTilt P l
  let b := curveHeightAtTilt P h
  have hab : a ≤ b := (curveHeightAtTilt_strictMonoOn P).monotoneOn hl hh hlh
  have ha : a ∈ arcticHeightRange P := curveHeightAtTilt_mem_range P hl
  have hb : b ∈ arcticHeightRange P := curveHeightAtTilt_mem_range P hh
  have hmem (y : ℝ) (hy : y ∈ uIcc a b) : y ∈ arcticHeightRange P := by
    rw [uIcc_of_le hab] at hy
    exact ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩
  let F := arcticActionPrimitive P ∘ curveTiltAtHeight P
  let g := fun y => freePathAction P.weights (deriv (arcticGraph P) y)
  have hF (y : ℝ) (hy : y ∈ uIcc a b) : HasDerivAt F (g y) y := by
    let u := curveTiltAtHeight P y
    have hU := curveTiltAtHeight_pos P (hmem y hy)
    have h := (hasDerivAt_arcticActionPrimitive P hU).comp y
      (hasDerivAt_curveTiltAtHeight P (hmem y hy))
    have hag := (hasDerivAt_arcticGraph P (hmem y hy)).deriv
    dsimp [g]
    rw [hag]
    apply h.congr_deriv
    have hN := (deriv_curveHeightAtTilt_pos P hU).ne'
    field_simp [hN]
  have hG (y : ℝ) (hy : y ∈ uIcc a b) : ContinuousWithinAt g (uIcc a b) y := by
    have hY := hmem y hy
    have hU := curveTiltAtHeight_pos P hY
    have hv : 0 < stepMean P.weights (curveTiltAtHeight P y) := by
      rw [stepMean_eq_rowSlope]
      exact rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _) hU
    have hpath := (hasDerivAt_freePathAction P.weights hv).continuousAt
    have hspeed := (hasDerivAt_stepMean P.weights hU).continuousAt
    have htilt := (hasDerivAt_curveTiltAtHeight P hY).continuousAt
    have hc₁ : ContinuousAt (stepMean P.weights ∘ curveTiltAtHeight P) y :=
      ContinuousAt.comp hspeed htilt
    have hc₂ : ContinuousAt (freePathAction P.weights ∘ (stepMean P.weights ∘ curveTiltAtHeight P)) y :=
      ContinuousAt.comp hpath hc₁
    have hc : ContinuousWithinAt
        (fun z => freePathAction P.weights (stepMean P.weights (curveTiltAtHeight P z))) (uIcc a b) y :=
      hc₂.continuousWithinAt
    apply hc.congr
    · intro z hz
      dsimp only [g]
      rw [(hasDerivAt_arcticGraph P (hmem z hz)).deriv]
    · dsimp only [g]
      rw [(hasDerivAt_arcticGraph P hY).deriv]
  change (∫ y in a..b, g y) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (ContinuousOn.intervalIntegrable hG)]
  dsimp only [F, Function.comp_apply, a, b]
  rw [curveTiltAtHeight_curveHeightAtTilt P hl, curveTiltAtHeight_curveHeightAtTilt P hh]

/-- The exact excess action formula (4.15), with constant tangent speeds
on the two segments. -/
theorem arcticRate_eq_excess_tangentAction (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) :
    let l := leftTangentTilt P z
    let h := rightTangentTilt P z
    let yl := curveHeightAtTilt P l
    let yh := curveHeightAtTilt P h
    arcticRate P z =
      (z.2 - yl) * freePathAction P.weights (stepMean P.weights l) +
      (yh - z.2) * freePathAction P.weights (stepMean P.weights h) -
        ∫ y in yl..yh, freePathAction P.weights (deriv (arcticGraph P) y) := by
  let l := leftTangentTilt P z
  let h := rightTangentTilt P z
  have hl : 0 < l := (leftTangentTilt_spec P hz).1.1
  have hlh : l < h := (leftTangentTilt_spec P hz).1.2.trans (rightTangentTilt_spec P hz).1
  have hh := hl.trans hlh
  have hm := (leftTangentTilt_spec P hz).2
  have hp := (rightTangentTilt_spec P hz).2
  rw [tangentAtTilt_eq_secant_add] at hm hp
  dsimp only
  rw [arcticGraph_action_eq_primitive P hl hlh.le]
  simp only [arcticRate, arcticActionPrimitive]
  let F := boundaryFreeEnergyForRegime P
  let A := freePathAction P.weights
  let v := stepMean P.weights
  let y := curveHeightAtTilt P
  change (h - l) * z.1 + z.2 * (rowFreeEnergy P.weights h - rowFreeEnergy P.weights l) - F h + F l =
    (z.2 - y l) * A (v l) + (y h - z.2) * A (v h) -
      ((y h * A (v h) - (h * secantMeanAtTilt P h - F h)) -
       (y l * A (v l) - (l * secantMeanAtTilt P l - F l)))
  have hAl : A (v l) = -l * v l - rowFreeEnergy P.weights l :=
    freePathAction_at_mean P.weights hl
  have hAh : A (v h) = -h * v h - rowFreeEnergy P.weights h :=
    freePathAction_at_mean P.weights hh
  rw [hAl, hAh]
  change secantMeanAtTilt P l + v l * z.2 = z.1 at hm
  change secantMeanAtTilt P h + v h * z.2 = z.1 at hp
  linear_combination -h * hp + l * hm

end

end SixVertexJams.Probe
