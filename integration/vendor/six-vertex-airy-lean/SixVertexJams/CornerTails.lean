import SixVertexJams.ArcticCornerShape

namespace SixVertexJams.ArcticCorner

open Set Spectral WindowLowerTail

/-- The first estimate in Theorem 1.4 under the original law at a reflected corner. -/
theorem exists_twoSided_row_tail (corner : ArcticCorner) (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange (corner.parameters P)) :
    ∃ C > 0, ∃ c > 0, ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      y ∈ I → 0 ≤ M →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        M * (n + 1 : ℝ) ^ (1 / 3 : ℝ) ≤
          |(outerPosition (corner.reflection (n + 1) σ) (j.val + 1) : ℝ) -
            (n + 1 : ℝ) * arcticGraph (corner.parameters P) y|) ≤
        C * Real.exp (-c * (M * Real.sqrt M)) := by
  obtain ⟨C, hC, c, hc, h⟩ := exists_arctic_row_twoSided_tail (corner.parameters P) I hI hSub
  refine ⟨C, hC, c, hc, ?_⟩
  intro n j M y hy hM
  have hRow := h n j M hy hM
  rwa [← probabilityOnConfigurations_reflection corner P] at hRow

/-- The second estimate in Theorem 1.4, including the finite-size prefactor,
the sharp 4/3 exponent and its remainder, in the same corner coordinates. -/
theorem exists_sharp_upper_row_tail (corner : ArcticCorner) (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange (corner.parameters P)) :
    ∃ C > 0, ∃ ε > 0, ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      let χ := arcticPhaseScale (corner.parameters P) (curveTiltAtHeight (corner.parameters P) y)
      y ∈ I → 0 < M → M ≤ ε * (n + 1 : ℝ) ^ (2 / 3 : ℝ) →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        (n + 1 : ℝ) * arcticGraph (corner.parameters P) y +
          χ * M * (n + 1 : ℝ) ^ (1 / 3 : ℝ) ≤
          (outerPosition (corner.reflection (n + 1) σ) (j.val + 1) : ℝ)) ≤
        (1 + C * Real.sqrt M / (n + 1 : ℝ) ^ (1 / 3 : ℝ)) *
          Real.exp (-(4 / 3 : ℝ) * M ^ (3 / 2 : ℝ) +
            C * M ^ (5 / 2 : ℝ) / (n + 1 : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC, ε, hε, h⟩ := exists_arctic_compact_row_moderate_deviation
    (corner.parameters P) I hI hSub
  refine ⟨C, hC, ε, hε, ?_⟩
  intro n j M y χ hy hM hRange
  have hRow := h n j M hy hM hRange
  rwa [← probabilityOnConfigurations_reflection corner P] at hRow

end SixVertexJams.ArcticCorner
