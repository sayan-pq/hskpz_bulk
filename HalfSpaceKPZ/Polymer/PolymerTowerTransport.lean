module

public import HalfSpaceKPZ.Polymer.PolymerAnchorConditional
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! # Transferring an anchored equality from full to symmetric weights -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- An equality of joint anchored laws persists when the anchor marginal is
replaced by an absolutely continuous one and the conditional kernels are
kept fixed. -/
theorem compProd_eq_of_anchor_absolutelyContinuous
    {D O : Type*} [MeasurableSpace D] [MeasurableSpace O] [StandardBorelSpace O] [Nonempty O]
    (μ ν : Measure D) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : ν ≪ μ)
    (κ η : Kernel D O) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : μ.compProd κ = μ.compProd η) :
    ν.compProd κ = ν.compProd η := by
  have hκ := condKernel_compProd μ κ
  have hrep : μ.compProd κ = (μ.compProd κ).fst.compProd η := by
    rw [Measure.fst_compProd]
    exact h
  have hη := eq_condKernel_of_measure_eq_compProd η hrep
  rw [Measure.fst_compProd] at hη
  apply Measure.compProd_congr
  apply hν.ae_eq
  filter_upwards [hκ,hη] with x hκx hηx
  exact hκx.symm.trans hηx.symm

/-- Transfer an equality of anchored laws from the full log-gamma square
to the symmetric square. -/
theorem grskAnchor_compProd_eq_of_full {O : Type*} [MeasurableSpace O] [StandardBorelSpace O]
    [Nonempty O] (n : ℕ) (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < θ + α)
    (κ η : Kernel (GRSKAnchorDiag (n+1)) O) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : (grskFullAnchorLaw n θ).fst.fst.compProd κ = (grskFullAnchorLaw n θ).fst.fst.compProd η) :
    (grskSymmetricAnchorLaw n θ α).fst.compProd κ = (grskSymmetricAnchorLaw n θ α).fst.compProd η := by
  let hF := grskFullAnchorLaw_isProbability n hθ
  let hS := grskSymmetricAnchorLaw_isProbability n hθ hα
  exact compProd_eq_of_anchor_absolutelyContinuous _ _
    (grskAnchorDiagonal_absolutelyContinuous n θ α hθ hα) κ η h

end HalfSpaceKPZ.Polymer
