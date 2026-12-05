module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEarlyBranchAllRanks
public import HalfSpaceKPZ.Polymer.KPZRankedSoftGibbsDilation

/-! # The unconditional soft Gibbs law of the actual continuum ensemble -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- At every positive fixed duration, each canonical ranked continuum
version has exact soft Gibbs resampling conditional on the full exterior. -/
theorem oyGaussianRankedPathVersion_topBlockSoftGibbs {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) :
    OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map G.paths) :=
  oyGaussianRankedPathVersion_topBlockSoftGibbs_of_todaBridge actualOYRankedTodaBridgeLaw_proved G

/-- The actual scaled continuum law has variance-two soft resampling on
every deterministic upper block window with each exterior prefix. -/
theorem oyLargeDurationRankedPaths_actualPrefixScaledSoftGibbs {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    let c := (landscapeSHEInverseTemperature t).toNNReal
    let ν := whiteNoiseLaw.map (oyLargeDurationRankedPaths G)
    let E := oySpatialTopBlockPrefixExterior m k a T
    let I := oySpatialTopBlockWindow m a T
    ν.map (fun f ↦ (E f,I f)) = (ν.map E).compProd (kpzScaledSoftPrefixKernel m k a hT c) :=
  oyLargeDurationRankedPaths_prefixScaledSoftGibbs G
    (oyGaussianRankedPathVersion_topBlockSoftGibbs G) m k a T hT

/-- The variance-two soft bridge kernel on the full exterior of the scaled
top block. Its coefficients are the exact scaled Toda interaction. -/
def kpzScaledSoftKernel (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) :
    Kernel (OYSpatialTopBlockExterior m a T) (Fin (m+1) → C(Set.Iic T,ℝ)) :=
  (kpzScaledSoftPrefixKernel m 0 a hT c).comap (prefixProductProjection 1)
    (measurable_prefixProductProjection 1)

instance (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) :
    IsMarkovKernel (kpzScaledSoftKernel m a hT c) := by
  unfold kpzScaledSoftKernel
  infer_instance

theorem kpzScaledSoftKernel_apply_eq_prefix (m k : ℕ) (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (c : ℝ≥0) (p : OYSpatialTopBlockExterior m a T) :
    kpzScaledSoftKernel m a hT c p =
      kpzScaledSoftPrefixKernel m k a hT c (prefixProductProjection (k+1) p) := by
  rw [kpzScaledSoftKernel,Kernel.comap_apply,kpzScaledSoftPrefixKernel_apply,kpzScaledSoftPrefixKernel_apply]
  rfl

/-- The exact Gibbs identity of the actual scaled top block conditional on
the whole exterior, including all lower curves. -/
theorem oyLargeDurationRankedPaths_actualScaledSoftGibbs {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    let c := (landscapeSHEInverseTemperature t).toNNReal
    let ν := whiteNoiseLaw.map (oyLargeDurationRankedPaths G)
    let E := oySpatialTopBlockExterior m a T
    let I := oySpatialTopBlockWindow m a T
    ν.map (fun f ↦ (E f,I f)) = (ν.map E).compProd (kpzScaledSoftKernel m a hT c) := by
  intro c ν E I
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_oyLargeDurationRankedPaths G).aemeasurable).mpr inferInstance
  exact oySpatialTopBlockLaw_of_prefix ν m a T (kpzScaledSoftKernel m a hT c)
    (fun k ↦ kpzScaledSoftPrefixKernel m k a hT c)
    (fun k ↦ kpzScaledSoftKernel_apply_eq_prefix m k a hT c)
    (fun k ↦ oyLargeDurationRankedPaths_actualPrefixScaledSoftGibbs G m k a T hT)

end HalfSpaceKPZ.Polymer
