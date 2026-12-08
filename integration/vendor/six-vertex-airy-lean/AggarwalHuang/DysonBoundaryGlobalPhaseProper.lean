import AggarwalHuang.DysonBoundaryGlobalPhaseCompact
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Properness of the actual real phase coordinate on a half-phase level

Every compact interval of real phase has an actual compact preimage. This
prevents a local steep branch from escaping at finite phase height.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

def dysonHalfPhaseLevel {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (k : ℕ) : Set ℂ :=
  {w | 0 < w.im ∧ (finiteDysonPhase t E x w).im=Real.pi*((k:ℝ)+1/2)}

def dysonHalfPhaseCoordinate {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (k : ℕ)
    (w : dysonHalfPhaseLevel x t E k) : ℝ := (finiteDysonPhase t E x w).re

theorem continuousOn_finiteDysonPhase_upper {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) :
    ContinuousOn (finiteDysonPhase t E x) {w : ℂ | 0 < w.im} := by
  intro w hw
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))
  exact (hasDerivAt_finiteDysonPhase x ht E w hSlit).continuousAt.continuousWithinAt

theorem continuous_dysonHalfPhaseCoordinate {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (k : ℕ) :
    Continuous (dysonHalfPhaseCoordinate x t E k) :=
  Complex.continuous_re.comp ((continuousOn_finiteDysonPhase_upper x ht E).comp_continuous
    continuous_subtype_val (fun w => w.prop.1))

theorem isProperMap_dysonHalfPhaseCoordinate {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (k : ℕ) :
    IsProperMap (dysonHalfPhaseCoordinate x t E k) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_dysonHalfPhaseCoordinate x ht E k,?_⟩
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℝ)
  let S := dysonHalfPhaseStrip x t E k (-R) R
  have hSC : IsCompact S := isCompact_dysonHalfPhaseStrip x ht E k (-R) R
  have hPC : ContinuousOn (fun w => (finiteDysonPhase t E x w).re) S :=
    Complex.continuous_re.comp_continuousOn
      ((continuousOn_finiteDysonPhase_upper x ht E).mono (fun _ hw => hw.1))
  have hClosed : IsClosed (S ∩ (fun w => (finiteDysonPhase t E x w).re) ⁻¹' K) :=
    hPC.preimage_isClosed_of_isClosed hSC.isClosed hK.isClosed
  have hCompact : IsCompact (S ∩ (fun w => (finiteDysonPhase t E x w).re) ⁻¹' K) :=
    hSC.of_isClosed_subset hClosed inter_subset_left
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hEq : (Subtype.val : dysonHalfPhaseLevel x t E k → ℂ) ''
      (dysonHalfPhaseCoordinate x t E k ⁻¹' K)=
        S ∩ (fun w => (finiteDysonPhase t E x w).re) ⁻¹' K := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hAbs : |(finiteDysonPhase t E x z).re| ≤ R := by
        have h := hR hz
        simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,dysonHalfPhaseCoordinate] using h
      exact ⟨⟨z.prop.1,z.prop.2,(abs_le.mp hAbs).1,(abs_le.mp hAbs).2⟩,hz⟩
    · rintro ⟨hw,hK⟩
      exact ⟨⟨w,hw.1,hw.2.1⟩,hK,rfl⟩
  rw [hEq]
  exact hCompact

end
end AggarwalHuang
