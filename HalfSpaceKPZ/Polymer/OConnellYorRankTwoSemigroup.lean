module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoHiddenKernel
public import HalfSpaceKPZ.Probability.BridgeBarrier

/-! # The two-line fixed-horizon hidden/visible transition identity -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Interval Topology

namespace HalfSpaceKPZ.Polymer

/-- The terminal carrier coordinates with finite initial visible and
hidden states. The driving half-gap has variance one half per time. -/
@[expose] def oyRankTwoCarrierStep (T : ℝ≥0) (x v : ℝ) (p : C(ℝ≥0,ℝ)) : ℝ × ℝ :=
  let V (t : ℝ) := v+p t.toNNReal/√2
  let A := exp (x+v)+(∫ t in 0..(T:ℝ), exp (2*V t))
  (log A-V T,V T)

/-- The carrier started from the singular narrow-wedge entrance. -/
@[expose] def oyRankTwoCarrierEntrance (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : ℝ × ℝ :=
  let V (t : ℝ) := p t.toNNReal/√2
  let A := ∫ t in 0..(T:ℝ), exp (2*V t)
  (log A-V T,V T)

/-- The scalar relative-coordinate Feynman–Kac transition of the
rank-two Toda interaction, at the same clock and variance. -/
@[expose] def oyRankTwoRelativeTodaDensity (T : ℝ≥0) (x y : ℝ) : ℝ :=
  heatKernel (T/2) (y-x) * ∫ p,
    exp (-(∫ t in 0..(T:ℝ), exp (-2*scaledBrownianBridgePath (√2)⁻¹ T x y p t.toNNReal)))
      ∂brownianPathLaw

/-- The unresolved finite-initial-state semigroup intertwining. A
hidden sample from the normalized link at `x`, propagated by the
carrier, has the stated joint terminal density. Integrating out `v`
gives the relative-coordinate ground-state transition. -/
@[expose] def OYRankTwoHiddenSemigroupIntertwining : Prop :=
  ∀ (T : ℝ≥0), 0 < T → ∀ x : ℝ,
    ((oyRankTwoHiddenKernel x).prod brownianPathLaw).map (fun p ↦ oyRankTwoCarrierStep T x p.1 p.2) =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal
        (oyRankTwoRelativeTodaDensity T x p.1 * oyRankTwoHiddenWeight p.1 p.2 /
          oyRankTwoHiddenGroundState x))

end HalfSpaceKPZ.Polymer
