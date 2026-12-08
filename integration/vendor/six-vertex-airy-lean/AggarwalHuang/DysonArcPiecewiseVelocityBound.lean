import AggarwalHuang.DysonContourSubarcs

/-! # Essential velocity bounds follow from two genuine C1 path pieces -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem DysonContourArc.velocity_eq_deriv_of_path_eqOn_piece {a b c d q : ℝ}
    (U : DysonContourArc a b) (g : ℝ → ℂ) (hg : Differentiable ℝ g)
    (hPath : EqOn g U.path (Icc c d)) (hq : q ∈ Ioo a b) (hqPiece : q ∈ Ioo c d) :
    U.velocity q=deriv g q := by
  have hMem : ∀ᶠ y in 𝓝 q,y ∈ Icc c d := Icc_mem_nhds hqPiece.1 hqPiece.2
  have hEq : g =ᶠ[𝓝 q] U.path := hMem.mono (fun y hy => hPath hy)
  have hD : HasDerivWithinAt g (U.velocity q) (Ioi q) q :=
    (U.hasDerivWithinAt_path q hq).congr_of_eventuallyEq
      (hEq.filter_mono nhdsWithin_le_nhds) (hPath ⟨hqPiece.1.le,hqPiece.2.le⟩)
  exact (UniqueDiffWithinAt.eq_deriv (Ioi q) (uniqueDiffWithinAt_Ioi q)
    (hg q).hasDerivAt.hasDerivWithinAt hD).symm

theorem DysonContourArc.exists_ae_velocity_bound_of_two_C1_pieces {a b c : ℝ}
    (U : DysonContourArc a b)
    (g h : ℝ → ℂ) (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hgD : Continuous (deriv g)) (hhD : Continuous (deriv h))
    (hLeft : EqOn g U.path (Icc a c)) (hRight : EqOn h U.path (Icc c b)) :
    ∃ B : ℝ,∀ᵐ q : ℝ ∂volume.restrict (Icc a b),‖U.velocity q‖ ≤ B := by
  obtain ⟨B₁,hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hgD.continuousOn
  obtain ⟨B₂,hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hhD.continuousOn
  refine ⟨max B₁ B₂,?_⟩
  have hNoA : ∀ᵐ q : ℝ ∂volume,q ≠ a := ae_iff.mpr (by simp)
  have hNoB : ∀ᵐ q : ℝ ∂volume,q ≠ b := ae_iff.mpr (by simp)
  have hNoC : ∀ᵐ q : ℝ ∂volume,q ≠ c := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hNoA,
    ae_restrict_of_ae hNoB,ae_restrict_of_ae hNoC] with q hq hqa hqb hqc
  have hqI : q ∈ Ioo a b := ⟨lt_of_le_of_ne hq.1 hqa.symm,lt_of_le_of_ne hq.2 hqb⟩
  by_cases hqC : q < c
  · have hqL : q ∈ Icc a c := ⟨hq.1,hqC.le⟩
    rw [U.velocity_eq_deriv_of_path_eqOn_piece g hg hLeft hqI ⟨hqI.1,hqC⟩]
    exact (hB₁ q hqL).trans (le_max_left _ _)
  · have hqC' : c < q := lt_of_le_of_ne (le_of_not_gt hqC) hqc.symm
    have hqR : q ∈ Icc c b := ⟨hqC'.le,hq.2⟩
    rw [U.velocity_eq_deriv_of_path_eqOn_piece h hh hRight hqI ⟨hqC',hqI.2⟩]
    exact (hB₂ q hqR).trans (le_max_right _ _)

end
end AggarwalHuang
