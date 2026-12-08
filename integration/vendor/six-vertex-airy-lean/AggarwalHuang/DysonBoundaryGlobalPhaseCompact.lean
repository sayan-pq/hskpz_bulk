import AggarwalHuang.DysonBoundaryGlobalPhaseStrip
import AggarwalHuang.DysonPhaseInfinity
import AggarwalHuang.DysonPhaseCriticalPoint

/-!
# Actual compact half-phase strips and regularity away from the saddle

The half-phase strip is compact inside the upper half-plane. Its height is
uniformly positive, and the actual phase derivative is uniformly nonzero
after removing any positive-radius neighborhood of its sole upper saddle.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem isCompact_dysonHalfPhaseStrip {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (E : ℝ) (k : ℕ) (A B : ℝ) :
    IsCompact (dysonHalfPhaseStrip x t E k A B) := by
  apply (Metric.isCompact_iff_isClosed_bounded).mpr
  refine ⟨isClosed_dysonHalfPhaseStrip x ht E k A B,?_⟩
  apply (isBounded_finiteDysonPhase_strip ht E x A B (Real.pi*((k:ℝ)+1/2))).subset
  intro w hw
  exact ⟨⟨hw.2.2.1,hw.2.2.2⟩,hw.2.1⟩

theorem exists_height_lower_bound_dysonHalfPhaseStrip {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (E : ℝ) (k : ℕ) (A B : ℝ) :
    ∃ ε : ℝ,0 < ε ∧ ∀ w ∈ dysonHalfPhaseStrip x t E k A B,ε ≤ w.im :=
  (isCompact_dysonHalfPhaseStrip x ht E k A B).exists_forall_le'
    Complex.continuous_im.continuousOn (fun _ hw => hw.1)

theorem exists_source_distance_lower_bound_dysonHalfPhaseStrip {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (k : ℕ) (A B : ℝ) :
    ∃ ε : ℝ,0 < ε ∧ ∀ w ∈ dysonHalfPhaseStrip x t E k A B,∀ i,
      ε ≤ ‖w-(x i:ℂ)‖ := by
  obtain ⟨ε,hε,hHeight⟩ := exists_height_lower_bound_dysonHalfPhaseStrip x ht E k A B
  refine ⟨ε,hε,?_⟩
  intro w hw i
  have h := Complex.im_le_norm (w-(x i:ℂ))
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at h
  exact (hHeight w hw).trans h

theorem continuousOn_deriv_finiteDysonPhase_upper {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) :
    ContinuousOn (deriv (finiteDysonPhase t E x)) {w : ℂ | 0 < w.im} := by
  have hDiff : DifferentiableOn ℂ (finiteDysonPhase t E x) {w : ℂ | 0 < w.im} := by
    intro w hw
    have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))
    exact (hasDerivAt_finiteDysonPhase x ht E w hSlit).differentiableAt.differentiableWithinAt
  exact (hDiff.deriv (isOpen_lt continuous_const Complex.continuous_im)).continuousOn

theorem exists_deriv_lower_bound_dysonHalfPhaseStrip_away_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) (k : ℕ) (A B : ℝ) :
    let E := dysonGraphEdge t x u v
    let S := dysonHalfPhaseStrip x t E k A B \ Metric.ball (stieltjesSpectralPoint u v) r
    ∃ c : ℝ,0 < c ∧ ∀ w ∈ S,c ≤ ‖deriv (finiteDysonPhase t E x) w‖ := by
  intro E S
  have hCompact : IsCompact S := (isCompact_dysonHalfPhaseStrip x ht E k A B).diff Metric.isOpen_ball
  have hC : ContinuousOn (fun w => ‖deriv (finiteDysonPhase t E x) w‖) S :=
    (continuousOn_deriv_finiteDysonPhase_upper x ht E).norm.mono (fun _ hw => hw.1.1)
  apply hCompact.exists_forall_le' hC
  intro w hw
  apply norm_pos_iff.mpr
  apply deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass hw.1.1
  intro he
  apply hw.2
  rw [he,Metric.mem_ball,dist_self]
  exact hr

end
end AggarwalHuang
