module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeActualEntrance

/-! # The actual and branched initial triangles become close together -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The auxiliary bottom sample below the actual middle row and an
independent complete triangle below the prescribed upper row. -/
@[expose] def oyRankThreeInitialCoupling (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    Measure ((Fin 1 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  (oyGiventalRankHiddenKernel 0 y).prod (oyRankThreeHiddenTriangle x)

private theorem rankThreeEntranceMiddle_norm_le (t : ℝ) (p : OYRankThreeHiddenOffsets) :
    ‖oyRankThreeEntranceMiddle t p-(![log t,-log t] : Fin 2 → ℝ)‖ ≤ ‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr
  intro i
  fin_cases i
  · change |log t+p.1-log t| ≤ ‖p‖
    rw [show log t+p.1-log t = p.1 by ring]
    exact le_max_left _ _
  · change |-log t+p.2.1-(-log t)| ≤ ‖p‖
    rw [show -log t+p.2.1-(-log t) = p.2.1 by ring]
    exact (le_max_left _ _).trans (le_max_right _ _)

/-- Conditional on an actual deterministic input sample, restarting
from its middle row or from an independently branched middle row gives
nearby initial middle and bottom rows as the restart time approaches zero. -/
theorem tendsto_oyRankThreeInitialCoupling_discrepancy (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    let x (t : ℝ) (i : Fin 3) := oyRankedLogPartition 2 1 f i t
    let y (t : ℝ) (i : Fin 2) := oyRankedLogPartition 1 1 (fun j ↦ f (j+1)) i t
    Tendsto (fun t ↦ (oyRankThreeInitialCoupling (x t) (y t)).real
      {p | ε ≤ ‖y t-p.2.1‖+|p.1 0-p.2.2 0|}) (𝓝[>] 0) (𝓝 0) := by
  let x (t : ℝ) (i : Fin 3) := oyRankedLogPartition 2 1 f i t
  let y (t : ℝ) (i : Fin 2) := oyRankedLogPartition 1 1 (fun j ↦ f (j+1)) i t
  let d := ε/5
  have hd : 0 < d := by dsimp [d]; positivity
  have hB := tendsto_oyRankThreeActualHiddenTriangle_tail f h₀ d hd
  have hL := tendsto_oyRankTwoActualHidden_tail (fun j ↦ f (j+1)) (fun j ↦ h₀ (j+1)) d hd
  have hNear : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖y t-(![log t,-log t] : Fin 2 → ℝ)‖ < d := by
    have h := (tendsto_oyRankTwoActualEntranceDeviation (fun j ↦ f (j+1)) (fun j ↦ h₀ (j+1))).norm
    rw [norm_zero] at h
    exact h (Iio_mem_nhds hd)
  have hBound := hL.add hB
  simp only [zero_add] at hBound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [hNear] with t ht
  let D₁ := Fin 1 → ℝ
  let D₂ := (Fin 2 → ℝ) × (Fin 1 → ℝ)
  let P := oyGiventalRankHiddenKernel 0 (y t)
  let Q := oyRankThreeHiddenTriangle (x t)
  let E := oyRankThreeTriangleOffsets t
  let R : Set D₁ := {p | d ≤ |p 0|}
  let B : Set OYRankThreeHiddenOffsets := {p | d ≤ ‖p‖}
  let S : Set D₂ := E ⁻¹' B
  let A : Set (D₁ × D₂) := {p | ε ≤ ‖y t-p.2.1‖+|p.1 0-p.2.2 0|}
  have mR : MeasurableSet R := measurableSet_le measurable_const
    ((continuous_abs : Continuous (fun x : ℝ ↦ |x|)).measurable.comp (measurable_pi_apply (0 : Fin 1)))
  have mB : MeasurableSet B := measurableSet_le measurable_const continuous_norm.measurable
  have mS : MeasurableSet S := E.measurable mB
  have hA : A ⊆ (R ×ˢ univ) ∪ (univ ×ˢ S) := by
    intro p hp
    by_contra h
    have hpR : |p.1 0| < d := lt_of_not_ge (fun hr ↦ h (Or.inl ⟨hr,mem_univ _⟩))
    have hpS : ‖E p.2‖ < d := lt_of_not_ge (fun hs ↦ h (Or.inr ⟨mem_univ _,hs⟩))
    have hE : p.2 = (oyRankThreeEntranceMiddle t (E p.2),fun _ : Fin 1 ↦ (E p.2).2.2) :=
      (E.symm_apply_apply p.2).symm.trans (oyRankThreeTriangleOffsets_symm t _)
    have hY : ‖p.2.1-(![log t,-log t] : Fin 2 → ℝ)‖ ≤ ‖E p.2‖ := by
      conv_lhs => rw [hE]
      exact rankThreeEntranceMiddle_norm_le t (E p.2)
    have hZ : |p.2.2 0| ≤ ‖E p.2‖ := by
      conv_lhs => rw [hE]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hDiffY : ‖y t-p.2.1‖ ≤ ‖y t-(![log t,-log t] : Fin 2 → ℝ)‖+
        ‖p.2.1-(![log t,-log t] : Fin 2 → ℝ)‖ := by
      let a : Fin 2 → ℝ := ![log t,-log t]
      change ‖y t-p.2.1‖ ≤ ‖y t-a‖+‖p.2.1-a‖
      have h := dist_triangle (y t) a p.2.1
      rw [dist_comm a p.2.1] at h
      simpa only [dist_eq_norm] using h
    have hp' : ε ≤ ‖y t-p.2.1‖+|p.1 0-p.2.2 0| := hp
    have hDiffZ : |p.1 0-p.2.2 0| ≤ |p.1 0|+|p.2.2 0| := by
      simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le (p.1 0) 0 (p.2.2 0))
    dsimp [d] at hpR hpS ht
    linarith
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
  change (P.prod Q).real A ≤ P.real R+(Q.map E).real B
  have hU : (P.prod Q).real ((R ×ˢ univ) ∪ (univ ×ˢ S)) ≤
      (P.prod Q).real (R ×ˢ univ)+(P.prod Q).real (univ ×ˢ S) := measureReal_union_le _ _
  refine (measureReal_mono hA).trans (hU.trans ?_)
  simp only [measureReal_def,Measure.prod_prod,measure_univ,mul_one,one_mul,Measure.map_apply E.measurable mB,S]
  exact le_rfl

end HalfSpaceKPZ.Polymer
