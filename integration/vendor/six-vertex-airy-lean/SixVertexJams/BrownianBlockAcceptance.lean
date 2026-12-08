import SixVertexJams.BrownianBlockWall
import SixVertexJams.BrownianTube

namespace SixVertexJams.LineEnsemble

open Set MeasureTheory Brownian

noncomputable section

private theorem physicalTime_zero (a b : ℝ) : physicalTime a b unitTimeZero = a := by
  simp [unitTimeZero]

private theorem physicalTime_one (a b : ℝ) : physicalTime a b unitTimeOne = b := by
  simp [unitTimeOne]

theorem acceptsBlock_extractBlock (a b : ℝ) (k m : ℕ) (L : Ensemble) (hL : StrictlyOrdered L) :
    AcceptsBlock a b k m L (extractBlock a b k m L) := by
  refine ⟨fun i t => ?_, fun t => ?_, fun hk t => ?_⟩
  · simpa only [extractBlock, ContinuousMap.comp_apply, Fin.val_succ, Fin.coe_castSucc, ← Nat.add_assoc]
      using hL (k + i) (physicalTime a b t)
  · simpa only [extractBlock, ContinuousMap.comp_apply, Fin.val_last] using hL (k + m) (physicalTime a b t)
  · have he : k - 1 + 1 = k := Nat.sub_add_cancel hk
    simpa only [extractBlock, ContinuousMap.comp_apply, Fin.val_zero, Nat.add_zero, he]
      using hL (k - 1) (physicalTime a b t)

/-- Strictly ordered exterior data gives a positive Brownian acceptance probability. -/
theorem blockBridgeMeasure_acceptance_pos {diffusion a b : ℝ} (hd : 0 < diffusion) (hab : a < b)
    (k m : ℕ) (L : Ensemble) (hL : StrictlyOrdered L) :
    0 < blockBridgeMeasure diffusion a b k m L {Z | AcceptsBlock a b k m L Z} := by
  let c := Real.sqrt (diffusion * (b - a))
  have hc : 0 < c := Real.sqrt_pos.2 (mul_pos hd (sub_pos.2 hab))
  let P := extractBlock a b k m L
  let T := affineBridgeBlock diffusion a b k m L
  let z (i : Fin (m + 1)) : UnitPath :=
    c⁻¹ • (P i - unitChord (L (k + i) a) (L (k + i) b))
  have hz0 (i : Fin (m + 1)) : z i unitTimeZero = 0 := by
    simp only [z, P, extractBlock, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.comp_apply, physicalTime_zero, unitChord_zero, sub_self, smul_zero]
  have hz1 (i : Fin (m + 1)) : z i unitTimeOne = 0 := by
    simp only [z, P, extractBlock, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.comp_apply, physicalTime_one, unitChord_one, sub_self, smul_zero]
  have hTz : T z = P := by
    funext i
    change unitChord _ _ + c • z i = P i
    simp only [z, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_sub_cancel]
  let O : Set (Block m) := T ⁻¹' {Z | AcceptsBlock a b k m L Z}
  have hO : IsOpen O := (isOpen_acceptsBlock a b k m L).preimage
    (continuous_affineBridgeBlock diffusion a b k m L)
  have hMem : z ∈ O := by
    change AcceptsBlock a b k m L (T z)
    rw [hTz]
    exact acceptsBlock_extractBlock a b k m L hL
  obtain ⟨u, hu, hSub⟩ := isOpen_pi_iff'.mp hO z hMem
  have hBall (i : Fin (m + 1)) := Metric.isOpen_iff.mp (hu i).1 _ (hu i).2
  choose r hr hB using hBall
  let E (i : Fin (m + 1)) := Metric.ball (z i) (r i)
  have hEsub : univ.pi E ⊆ O := by
    intro f hf
    exact hSub (mem_univ_pi.mpr fun i => hB i (mem_univ_pi.mp hf i))
  have hPos (i : Fin (m + 1)) : 0 < brownianUnitBridgeMeasure (E i) :=
    brownianUnitBridgeMeasure_tube_pos (z i) (hz0 i) (hz1 i) (hr i)
  rw [blockBridgeMeasure, Measure.map_apply (measurable_affineBridgeBlock diffusion a b k m L)
    (isOpen_acceptsBlock a b k m L).measurableSet]
  apply lt_of_lt_of_le _ (measure_mono hEsub)
  rw [Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hPos i).ne')

end

end SixVertexJams.LineEnsemble
