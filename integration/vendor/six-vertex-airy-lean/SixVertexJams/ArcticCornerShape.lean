import SixVertexJams.ArcticFluctuationTails

namespace SixVertexJams

open Set Spectral Filter
open scoped Topology

noncomputable section

namespace Spectral.Parameters

/-- Interchange the two straight-vertex weights while retaining the regime. -/
def swapStraight (P : Parameters) : Parameters where
  regime := P.regime
  gammaMinus := P.gammaPlus
  gammaPlus := P.gammaMinus
  gammaMinus_pos := P.gammaPlus_pos
  gammaPlus_pos := P.gammaMinus_pos
  disordered_range := by
    intro h
    simpa only [show P.gammaPlus + P.gammaMinus = P.gammaMinus + P.gammaPlus from add_comm _ _,
      max_comm P.gammaPlus P.gammaMinus] using P.disordered_range h

@[simp] theorem swapStraight_weights (P : Parameters) : P.swapStraight.weights = P.weights.swap := by
  cases P
  simp [swapStraight, weights, Weights.swap, a, b, aAt, bAt, c, add_comm]

end Spectral.Parameters

/-- The four orientations in (1.2). -/
inductive ArcticCorner where
  | southEast
  | southWest
  | northEast
  | northWest

namespace ArcticCorner

def reflection (corner : ArcticCorner) (N : ℕ) : Configuration N ≃ Configuration N :=
  match corner with
  | .southEast => Equiv.refl _
  | .southWest => Configuration.reflectColumns N
  | .northEast => Configuration.reflectRows N
  | .northWest => Configuration.reflectBoth N

def parameters (corner : ArcticCorner) (P : Parameters) : Parameters :=
  match corner with
  | .southEast | .northWest => P
  | .southWest | .northEast => P.swapStraight

theorem probability_reflection (corner : ArcticCorner) {N : ℕ}
    (P : Parameters) (σ : Configuration N) :
    Configuration.probability (corner.parameters P).weights (corner.reflection N σ) =
      Configuration.probability P.weights σ := by
  cases corner
  · rfl
  · simpa only [parameters, reflection, Parameters.swapStraight_weights] using
      Configuration.probability_reflectColumns P.weights σ
  · simpa only [parameters, reflection, Parameters.swapStraight_weights] using
      Configuration.probability_reflectRows P.weights σ
  · exact Configuration.probability_reflectBoth P.weights σ

theorem probabilityOnConfigurations_reflection (corner : ArcticCorner) {N : ℕ}
    (P : Parameters) (event : Configuration N → Prop) :
    WindowLowerTail.probabilityOnConfigurations P.weights (fun σ => event (corner.reflection N σ)) =
      WindowLowerTail.probabilityOnConfigurations (corner.parameters P).weights event := by
  classical
  rw [WindowLowerTail.probabilityOnConfigurations_eq_sum, WindowLowerTail.probabilityOnConfigurations_eq_sum]
  apply Fintype.sum_equiv (corner.reflection N)
  intro σ
  rw [probability_reflection]

/-- The lattice shape estimate of Corollary 5.8 at each of the four corners,
using the reflected coordinates and the corresponding parameters of (1.2). -/
theorem exists_integerShape_tail (corner : ArcticCorner) (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange (corner.parameters P)) :
    ∃ C > 0, ∃ c > 0, ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      WindowLowerTail.probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        WindowLowerTail.integerShapeDeviation (corner.parameters P) I ε (corner.reflection (n + 1) σ)) ≤
        C * (n + 1 : ℝ) * Real.exp (-c * ε ^ (3 / 2 : ℝ) * (n + 1 : ℝ)) := by
  obtain ⟨C, hC, c, hc, hTail⟩ := WindowLowerTail.exists_arctic_integerShape_tail (corner.parameters P) I hI hSub
  refine ⟨C, hC, c, hc, ?_⟩
  intro n ε hε
  rw [probabilityOnConfigurations_reflection]
  exact hTail n ε hε

/-- The interpolation converges in probability at every reflected corner. -/
theorem interpolatedShape_tendsto_zero (corner : ArcticCorner) (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange (corner.parameters P)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => WindowLowerTail.probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
      WindowLowerTail.interpolatedShapeDeviation (corner.parameters P) I ε (corner.reflection (n + 1) σ)))
      atTop (𝓝 0) := by
  simpa only [probabilityOnConfigurations_reflection] using
    WindowLowerTail.arctic_interpolatedShape_tendsto_zero (corner.parameters P) I hI hSub hε

end ArcticCorner

end

end SixVertexJams
