import SixVertexJams.ParabolicScaling

/-! # Compact bounds for the derivatives of the arctic curve -/

namespace SixVertexJams.Spectral

open Set Filter
open scoped BigOperators Topology

noncomputable section

theorem analyticAt_rowSlope {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    AnalyticAt ℝ (rowSlope q) u := by
  apply (analyticAt_rowEnergy hq hu).deriv.neg.congr
  filter_upwards [Ioi_mem_nhds hu] with w hw
  simp only [Pi.neg_apply, deriv_rowEnergy hq hw, neg_neg]

theorem analyticAt_rowVariance {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    AnalyticAt ℝ (rowVariance q) u := by
  apply (analyticAt_rowEnergy hq hu).deriv.deriv.congr
  filter_upwards [Ioi_mem_nhds hu] with w hw
  exact deriv_deriv_rowEnergy hq hw

private theorem analyticAt_iteratedDeriv_curve {f : ℝ → ℝ} {u : ℝ}
    (h : AnalyticAt ℝ f u) (n : ℕ) : AnalyticAt ℝ (iteratedDeriv n f) u := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem uniform_abs_bound {ι : Type*} [Fintype ι] {K : Set ℝ}
    (hK : IsCompact K) (f : ι → ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ C > 0, ∀ u ∈ K, ∀ i, |f i u| ≤ C := by
  classical
  let g (u : ℝ) := ∑ i, |f i u|
  have hg : ContinuousOn g K := continuousOn_finset_sum _ fun i _ => (hf i).abs
  obtain ⟨M, hM⟩ := hK.bddAbove_image hg
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu i => ?_⟩
  have hsingle : |f i u| ≤ g u :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f j u)) (Finset.mem_univ i)
  exact hsingle.trans ((hM (mem_image_of_mem g hu)).trans (le_max_left _ _))

/-- For every order, the derivatives of `F`, `v`, `ν`, `x` and `y`, and
the reciprocals of `v`, `ν` and `y′`, are bounded on compact tilt sets. -/
theorem exists_arcticCurve_derivative_reciprocal_bound (P : Parameters) {K : Set ℝ}
    (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (n : ℕ) :
    let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
    ∃ C > 0, ∀ u ∈ K,
      |iteratedDeriv n (arcticBoundaryFreeEnergy P) u| ≤ C ∧
      |iteratedDeriv n (rowSlope q) u| ≤ C ∧
      |iteratedDeriv n (rowVariance q) u| ≤ C ∧
      |iteratedDeriv n (curveAbscissaAtTilt P) u| ≤ C ∧
      |iteratedDeriv n (curveHeightAtTilt P) u| ≤ C ∧
      (rowSlope q u)⁻¹ ≤ C ∧ (rowVariance q u)⁻¹ ≤ C ∧
      (deriv (curveHeightAtTilt P) u)⁻¹ ≤ C := by
  intro q
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let f : Fin 8 → ℝ → ℝ :=
    ![iteratedDeriv n (arcticBoundaryFreeEnergy P), iteratedDeriv n (rowSlope q),
      iteratedDeriv n (rowVariance q), iteratedDeriv n (curveAbscissaAtTilt P),
      iteratedDeriv n (curveHeightAtTilt P), fun u => (rowSlope q u)⁻¹,
      fun u => (rowVariance q u)⁻¹, fun u => (deriv (curveHeightAtTilt P) u)⁻¹]
  have hf (i : Fin 8) : ContinuousOn (f i) K := by
    intro u hu
    have hp : 0 < u := hpos hu
    have ha (g : ℝ → ℝ) (hg : AnalyticAt ℝ g u) :
        ContinuousWithinAt (iteratedDeriv n g) K u :=
      (analyticAt_iteratedDeriv_curve hg n).continuousAt.continuousWithinAt
    fin_cases i
    · exact ha _ (analyticAt_arcticBoundaryFreeEnergy P hp)
    · exact ha _ (analyticAt_rowSlope hq hp)
    · exact ha _ (analyticAt_rowVariance hq hp)
    · exact ha _ (analyticAt_curveAbscissaAtTilt P hp)
    · exact ha _ (analyticAt_curveHeightAtTilt P hp)
    · exact ((analyticAt_rowSlope hq hp).continuousAt.inv₀
        (rowSlope_pos hq hp).ne').continuousWithinAt
    · exact ((analyticAt_rowVariance hq hp).continuousAt.inv₀
        (rowVariance_pos hq hp).ne').continuousWithinAt
    · exact ((analyticAt_curveHeightAtTilt P hp).deriv.continuousAt.inv₀
        (deriv_curveHeightAtTilt_pos P hp).ne').continuousWithinAt
  obtain ⟨C, hC, hB⟩ := uniform_abs_bound hK f hf
  refine ⟨C, hC, fun u hu => ?_⟩
  exact ⟨hB u hu 0, hB u hu 1, hB u hu 2, hB u hu 3, hB u hu 4,
    (le_abs_self _).trans (hB u hu 5), (le_abs_self _).trans (hB u hu 6),
    (le_abs_self _).trans (hB u hu 7)⟩

end

end SixVertexJams.Spectral
