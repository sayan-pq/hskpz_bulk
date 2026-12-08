import SixVertexJams.ProbeWitnessBound
import SixVertexJams.InterpolatedShapeConcentration
import SixVertexJams.TopLinePointTightness

namespace SixVertexJams.WindowLowerTail

open Set Spectral Filter
open scoped Topology

noncomputable section

private theorem exists_arcticHeight_bracketingIntervals (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange P) (hNe : I.Nonempty) :
    ∃ A B a b : ℝ, A < a ∧ a ≤ b ∧ b < B ∧ I ⊆ Icc a b ∧ Icc A B ⊆ arcticHeightRange P := by
  obtain ⟨a, ha, hMin⟩ := hI.exists_isMinOn hNe continuous_id.continuousOn
  obtain ⟨b, hb, hMax⟩ := hI.exists_isMaxOn hNe continuous_id.continuousOn
  have hA := (hSub ha).1
  have hB : b < 1 - lowerEndpointAbscissa P := (hSub hb).2
  let A := a / 2
  let B := (b + (1 - lowerEndpointAbscissa P)) / 2
  refine ⟨A, B, a, b, by dsimp only [A]; linarith, hMin hb, by dsimp only [B]; linarith,
    fun t ht => ⟨hMin ht, hMax ht⟩, ?_⟩
  intro y hy
  exact ⟨(half_pos hA).trans_le hy.1, hy.2.trans_lt (by dsimp only [B]; linarith)⟩

/-- Theorem 1.5, two-sided cube-root deviations on an arbitrary compact set
of heights in the interior of the arctic graph. -/
theorem exists_arctic_row_twoSided_tail (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange P) :
    ∃ C > 0, ∃ c > 0, ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
      y ∈ I → 0 ≤ M →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        M * Q ≤ |(outerPosition σ (j.val + 1) : ℝ) - (n + 1 : ℝ) * arcticGraph P y|) ≤
        C * Real.exp (-c * (M * Real.sqrt M)) := by
  by_cases hNe : I.Nonempty
  · obtain ⟨A, B, a, b, hAa, hab, hbB, hIn, hOut⟩ := exists_arcticHeight_bracketingIntervals P I hI hSub hNe
    obtain ⟨Aw, Cw, cw, hAw, hCw, hcw, hWitness⟩ := exists_arcticWitnessFailure_tail P (Icc A B) isCompact_Icc hOut
    have hW (N : ℕ) (y M Q : ℝ) (hy : y ∈ Icc A B) (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hCube : Q ^ 3 = N) :=
      hWitness N y M Q (by
        have hN : 0 < (N : ℝ) := hCube ▸ pow_pos (zero_lt_one.trans_le hQ) 3
        exact_mod_cast hN) hy hQ hCube hM
    obtain ⟨C, hC, c, hc, hTail⟩ := exists_arctic_row_twoSided_tail_of_witness P hAa hab hbB hOut
      (zero_lt_one.trans_le hAw) hCw hcw hW
    refine ⟨C, hC, c, hc, ?_⟩
    intro n j M y Q hy hM
    exact hTail n j M (hIn hy) hM
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ hy _ => False.elim (hNe ⟨_, hy⟩)⟩

/-- The sharp upper bound in Theorem 1.5 for an arbitrary compact set. -/
theorem exists_arctic_compact_row_moderate_deviation (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange P) :
    ∃ C > 0, ∃ ε > 0, ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      let χ := arcticPhaseScale P (curveTiltAtHeight P y)
      y ∈ I → 0 < M → M ≤ ε * (n + 1 : ℝ) ^ (2 / 3 : ℝ) →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        (n + 1 : ℝ) * arcticGraph P y + χ * M * (n + 1 : ℝ) ^ (1 / 3 : ℝ) ≤
          (outerPosition σ (j.val + 1) : ℝ)) ≤
        (1 + C * Real.sqrt M / (n + 1 : ℝ) ^ (1 / 3 : ℝ)) *
          Real.exp (-(4 / 3 : ℝ) * M ^ (3 / 2 : ℝ) +
            C * M ^ (5 / 2 : ℝ) / (n + 1 : ℝ) ^ (2 / 3 : ℝ)) := by
  by_cases hNe : I.Nonempty
  · obtain ⟨A, B, a, b, hAa, hab, hbB, hIn, hOut⟩ := exists_arcticHeight_bracketingIntervals P I hI hSub hNe
    obtain ⟨C, hC, ε, hε, hTail⟩ := exists_arctic_row_moderate_deviation P hab
      (fun _ hy => hOut ⟨hAa.le.trans hy.1, hy.2.trans hbB.le⟩)
    exact ⟨C, hC, ε, hε, fun n j M hy hM hRange => hTail n j M (hIn hy) hM hRange⟩
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ hy _ _ => False.elim (hNe ⟨_, hy⟩)⟩

/-- Corollary 5.8 at the integer rows on a compact set of interior heights. -/
theorem exists_arctic_integerShape_tail (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange P) :
    ∃ C > 0, ∃ c > 0, ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      probabilityOnConfigurations P.weights (integerShapeDeviation (n := n) P I ε) ≤
        C * (n + 1 : ℝ) * Real.exp (-c * ε ^ (3 / 2 : ℝ) * (n + 1 : ℝ)) := by
  obtain ⟨C, hC, c, hc, hTail⟩ := exists_arctic_row_twoSided_tail P I hI hSub
  exact ⟨C, hC, c, hc, fun n ε hε => by
    rw [← mul_sqrt_eq_rpow_three_halves hε.le]
    exact integerShapeDeviation_probability_le P I hC hTail n hε⟩

/-- Uniform convergence in probability of the interpolated arctic edge on
every compact set of interior heights. -/
theorem arctic_interpolatedShape_tendsto_zero (P : Parameters) (I : Set ℝ)
    (hI : IsCompact I) (hSub : I ⊆ arcticHeightRange P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => probabilityOnConfigurations P.weights
      (interpolatedShapeDeviation (n := n) P I ε)) atTop (𝓝 0) := by
  by_cases hNe : I.Nonempty
  · obtain ⟨A, B, a, b, hAa, hab, hbB, hIn, hOut⟩ := exists_arcticHeight_bracketingIntervals P I hI hSub hNe
    let δ := min (a - A) (B - b)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hAa) (sub_pos.mpr hbB)
    have hab' := hAa.le.trans (hab.trans hbB.le)
    obtain ⟨C, hC, c, hc, hTail⟩ := exists_arctic_row_twoSided_tail P (Icc A B) isCompact_Icc hOut
    have hRows := integerShapeDeviation_tendsto_zero P (Icc A B) (half_pos hε) hc
      (fun n => integerShapeDeviation_probability_le P (Icc A B) hC hTail n (half_pos hε))
    have ht := interpolatedShapeDeviation_tendsto_zero P hab' hOut hδ hε hRows
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · intro n
      change 0 ≤ probabilityOnConfigurations P.weights (interpolatedShapeDeviation (n := n) P I ε)
      classical
      rw [probabilityOnConfigurations_eq_sum]
      exact Finset.sum_nonneg fun σ _ => ite_nonneg (Configuration.probability_pos P.weights σ).le le_rfl
    · intro n
      apply probabilityOnConfigurations_mono P.weights
      rintro σ ⟨y, hy, h⟩
      have hh := hIn hy
      exact ⟨y, ⟨by linarith only [hh.1, show δ ≤ a - A from min_le_left _ _],
        by linarith only [hh.2, show δ ≤ B - b from min_le_right _ _]⟩, h⟩
  · have h0 (n : ℕ) : probabilityOnConfigurations P.weights (interpolatedShapeDeviation (n := n) P I ε) = 0 :=
      probabilityOnConfigurations_eq_zero _ _ (fun _ ⟨y, hy, _⟩ => hNe ⟨y, hy⟩)
    simp only [h0]
    exact tendsto_const_nhds

/-- Proposition 5.9 for the actual top curve, with no additional model input. -/
theorem exists_arctic_topScaledLine_pointTail (P : Parameters) {u₀ u₁ : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) :
    ∃ C > 0, ∃ c > 0, ∀ T : ℝ, 0 ≤ T → ∃ Q₀ > 0,
      ∀ (n : ℕ) (u t M : ℝ), u ∈ Icc u₀ u₁ → |t| ≤ T → 0 ≤ M →
      Q₀ ≤ (n + 1 : ℝ) ^ (1 / 3 : ℝ) →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        M + 2 < |topScaledLine P σ u t + t ^ 2|) ≤
        C * Real.exp (-c * (M * Real.sqrt M)) := by
  let y := curveHeightAtTilt P
  let I := Icc (y u₀) (y u₁)
  have h₀ := curveHeightAtTilt_mem_range P hu₀
  have h₁ := curveHeightAtTilt_mem_range P (hu₀.trans_le hU)
  have hY : y u₀ ≤ y u₁ :=
    (curveHeightAtTilt_strictMonoOn P).monotoneOn hu₀ (hu₀.trans_le hU) hU
  have hI : I ⊆ arcticHeightRange P := fun _ h => ⟨h₀.1.trans_le h.1, h.2.trans_lt h₁.2⟩
  obtain ⟨A, B, a, b, hAa, hab, hbB, hIn, hOut⟩ := exists_arcticHeight_bracketingIntervals P I
    isCompact_Icc hI (nonempty_Icc.mpr hY)
  have hA : A < y u₀ := hAa.trans_le (hIn (left_mem_Icc.mpr hY)).1
  have hB : y u₁ < B := (hIn (right_mem_Icc.mpr hY)).2.trans_lt hbB
  obtain ⟨C, hC, c, hc, hTail⟩ := exists_arctic_row_twoSided_tail P (Icc A B) isCompact_Icc hOut
  exact exists_topScaledLine_pointTail P hu₀ hU hA hB hOut hC hc hTail

end

end SixVertexJams.WindowLowerTail
