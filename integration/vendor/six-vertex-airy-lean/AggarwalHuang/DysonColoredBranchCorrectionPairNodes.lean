import AggarwalHuang.DysonColoredReflectedBranchCorrectionPair

/-! # Colored branch corrections on native arcs avoiding the source nodes -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem nativeOriginalColoredBranchCorrectionPair_eq_count_correction_pair_of_nodes {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) (G : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ L) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {l u j k : ℝ} (hlu : l ≤ u) (hjk : j ≤ k)
    (A : DysonContourArc l u) (B : DysonContourArc j k)
    (hANodes : ∀ q ∈ Icc l u,∀ i,A.path q ≠ (x i:ℂ))
    (hAGraph : ∀ q ∈ Icc l u,(G.path (A.path q).im).re ≠ (A.path q).re)
    (hBGraph : ∀ q ∈ Icc j k,(G.path (B.path q).im).re ≠ (B.path q).re) :
    nativeOriginalColoredBranchCorrectionPair x t a b G A B=
      nativeReflectedBranchCorrectionPair A B (dysonGraphCountIntegrand x t a G) := by
  have hSepConj (z : ℂ) (h : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact h
  have hR (z : ℂ) (h : (G.path z.im).re ≠ z.re) :
      normalizedRationalGraphBranchCorrection x t a G A z=
        dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect A z := by
    rw [normalizedRationalGraphBranchCorrection,
      dyson_normalized_rational_graph_branch_correction_eq_count x ht a G hBound hVel hM h]
    ring
  have hE (z : ℂ) (h : (G.path z.im).re ≠ z.re) (hz : ∀ i,z ≠ (x i:ℂ)) :
      normalizedExponentialGraphBranchCorrection x t a b G B z=
        dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect B z := by
    rw [normalizedExponentialGraphBranchCorrection,
      dyson_normalized_exponential_graph_branch_correction_eq_count x ht a b G hBound hVel hM
        hz h]
    ring
  have hR₁ : B.integral (normalizedRationalGraphBranchCorrection x t a G A)=
      B.integral (fun z => dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect A z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hjk] at hq
    dsimp only
    rw [hR _ (hBGraph q hq)]
  have hR₂ : B.conjugate.integral (normalizedRationalGraphBranchCorrection x t a G A)=
      B.conjugate.integral (fun z => dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect A z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hjk] at hq
    dsimp only [DysonContourArc.conjugate]
    rw [hR _ (hSepConj _ (hBGraph q hq))]
  have hE₁ : A.integral (normalizedExponentialGraphBranchCorrection x t a b G B)=
      A.integral (fun z => dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect B z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hlu] at hq
    dsimp only
    rw [hE _ (hAGraph q hq) (hANodes q hq)]
  have hE₂ : A.conjugate.integral (normalizedExponentialGraphBranchCorrection x t a b G B)=
      A.conjugate.integral (fun z => dysonGraphCountIntegrand x t a G z*nativeReflectedSimplePoleLogDefect B z) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hlu] at hq
    dsimp only [DysonContourArc.conjugate]
    have hNZ : ∀ i,conj (A.path q) ≠ (x i:ℂ) := by
      intro i he
      apply hANodes q hq i
      have h := congrArg conj he
      simpa only [Complex.conj_conj,Complex.conj_ofReal] using h
    rw [hE _ (hSepConj _ (hAGraph q hq)) hNZ]
  unfold nativeOriginalColoredBranchCorrectionPair nativeReflectedBranchCorrectionPair
  rw [hR₁,hR₂,hE₁,hE₂]

end
end AggarwalHuang
