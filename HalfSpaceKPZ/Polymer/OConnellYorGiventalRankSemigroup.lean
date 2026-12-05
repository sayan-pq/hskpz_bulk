module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteInsertion
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankKernel
public import HalfSpaceKPZ.Polymer.BrownianTodaHTransform
public import HalfSpaceKPZ.Polymer.OConnellYorRankedSoftGibbs

/-! # The stochastic upgrade of adjacent-rank Givental insertion -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The lower row started at a finite point and propagated by the
Whittaker Doob transform. This expresses its complete path law by
positive-time observations and its initial value. -/
@[expose] def OYFiniteStartTodaLaw (n : ℕ)
    (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) : Prop :=
  ∀ y : Fin (n+1) → ℝ,
    (∀ᵐ w ∂P y, ∀ i, w i 0 = y i) ∧
    ∀ (k : ℕ) (t : Fin (k+1) → ℝ≥0), 0 < t 0 → StrictMono t →
      (P y).map (fun w j i ↦ w i (t j)) =
        volume.withDensity (fun z ↦ ENNReal.ofReal
          (brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState
            (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) y)
            (fun j ↦ (t j:ℝ)) z))

/-- Insert an independent Brownian input path into a given lower row
and read both the new upper row and the old lower row at time `T`. -/
@[expose] def oyGiventalFiniteInsertionEndpoint (n : ℕ) (T : ℝ≥0) (x : Fin (n+2) → ℝ)
    (p : (Fin (n+1) → C(ℝ,ℝ)) × C(ℝ≥0,ℝ)) : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) :=
  let w := p.2.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
  (fun i ↦ oyGiventalFiniteInsertion (n+1) x p.1 w i T,fun i ↦ p.1 i T)

/-- The stochastic adjacent-rank intertwining. An initial lower row
sampled from the branching law at `x` and evolved by its Toda law,
with one independent Brownian input, should have this joint terminal
law after geometric insertion. -/
@[expose] def OYAdjacentRankTodaSemigroupIntertwining : Prop :=
  ∀ (n : ℕ) (P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))) [IsMarkovKernel P],
    OYFiniteStartTodaLaw n P → ∀ (T : ℝ≥0), 0 < T → ∀ x : Fin (n+2) → ℝ,
      (((oyGiventalRankHiddenKernel n x).compProd P).snd.prod brownianPathLaw).map
        (oyGiventalFiniteInsertionEndpoint n T x) =
        (volume.withDensity (fun x' ↦ ENNReal.ofReal
          (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T x x'))).compProd
          (oyGiventalRankHiddenKernel n)

end HalfSpaceKPZ.Polymer
