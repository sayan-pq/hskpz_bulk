module

public import HalfSpaceKPZ.Polymer.HermiteEdgeAvoidingBridgeLimit

import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # The avoiding Hermite bridge limit on the nonnegative-time interval -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private def bridgeIicToRealWindow (T : ℝ≥0) : C(Iic T,Icc (0:ℝ) (T:ℝ)) :=
  ⟨fun t ↦ ⟨(t.val:ℝ), NNReal.zero_le_coe, by exact_mod_cast t.property⟩,
    (NNReal.continuous_coe.comp continuous_subtypeVal).subtype_mk _⟩

/-- Express the compact bridge on the corresponding nonnegative intervals. -/
def compactBridgeFamilyToIic {k : ℕ} (T : ℝ≥0) (f : CompactBridgeFamily k T) : Fin k → C(Iic T,ℝ) :=
  fun i ↦ (f i).comp (bridgeIicToRealWindow T)

theorem continuous_compactBridgeFamilyToIic {k : ℕ} (T : ℝ≥0) :
    Continuous (compactBridgeFamilyToIic (k := k) T) :=
  continuous_pi fun i ↦ (ContinuousMap.continuous_precomp (bridgeIicToRealWindow T)).comp (continuous_apply i)

theorem compactBridgeFamilyToIic_restrictBridgeFamily {k : ℕ} (T : ℝ≥0) (f : BrownianBridgeFamily k) :
    compactBridgeFamilyToIic T (restrictBridgeFamily T f) = fun i ↦ (f i).restrict (Iic T) := by
  funext i
  ext t
  rw [compactBridgeFamilyToIic,ContinuousMap.comp_apply,restrictBridgeFamily_apply]
  change f i ((t.val:ℝ).toNNReal) = f i t.val
  rw [Real.toNNReal_coe]

/-- Exact finite Hermite hard bridge law in the nonnegative interval
coordinates used by the Gibbs readout. -/
@[expose] def hermiteEdgeAvoidingBridgeIicLaw {k l u : ℕ} (a : ℝ) (T : ℝ≥0) (n : ℕ)
    (p : BrownianBridgeBandParameters k l u) : ProbabilityMeasure (Fin k → C(Iic T,ℝ)) :=
  (hermiteEdgeAvoidingBridgeLaw a T n p).map (compactBridgeFamilyToIic T)

/-- Hard-conditioned free bridge convergence along any sequence of Hermite
ranks tending to infinity, in the output coordinates of the Gibbs law. -/
theorem tendsto_hermiteEdgeAvoidingBridgeIicLaw_along {k l u : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    [LocallyCompactSpace (Iic T : Set ℝ≥0)]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (p : ℕ → BrownianBridgeBandParameters k l u) (p₀ : BrownianBridgeBandParameters k l u)
    (hp : Tendsto p atTop (𝓝 p₀))
    (hAccept : 0 < brownianBridgeFamilyReferenceKernel (√2) hT p₀
      (brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2))
    (hReg : ∀ᵐ f ∂brownianBridgeFamilyReferenceKernel (√2) hT p₀,
      f ∈ brownianBridgeWeakBandEvent T p₀.2.2.1 p₀.2.2.2 →
        f ∈ brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2) :
    Tendsto (fun n ↦ hermiteEdgeAvoidingBridgeIicLaw a T (N n) (p n)) atTop
      (𝓝 (((brownianAvoidingBridgeFamilyKernel (√2) hT p₀).toProbabilityMeasure).map
        (fun f i ↦ (f i).restrict (Iic T)))) := by
  let B := (brownianAvoidingBridgeFamilyKernel (√2) hT p₀).toProbabilityMeasure
  have hMap : (B.map (restrictBridgeFamily T)).map (compactBridgeFamilyToIic T) =
      B.map (fun f i ↦ (f i).restrict (Iic T)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_compactBridgeFamilyToIic T).measurable
      (continuous_restrictBridgeFamily T).measurable]
    congr 1
    exact funext (compactBridgeFamilyToIic_restrictBridgeFamily T)
  rw [← hMap]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_hermiteEdgeAvoidingBridgeLaw_along a hT N hN p p₀ hp hAccept hReg)
    (continuous_compactBridgeFamilyToIic T)

/-- The finite hard-bridge kernels converge as the rank tends to infinity
jointly with convergence of the entire exterior parameter. -/
theorem tendsto_hermiteEdgeAvoidingBridgeIicLaw_atTop_prod_nhds {k l u : ℕ} (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T) [LocallyCompactSpace (Iic T : Set ℝ≥0)]
    (p₀ : BrownianBridgeBandParameters k l u)
    (hAccept : 0 < brownianBridgeFamilyReferenceKernel (√2) hT p₀
      (brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2))
    (hReg : ∀ᵐ f ∂brownianBridgeFamilyReferenceKernel (√2) hT p₀,
      f ∈ brownianBridgeWeakBandEvent T p₀.2.2.1 p₀.2.2.2 →
        f ∈ brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2) :
    Tendsto (fun p : ℕ × BrownianBridgeBandParameters k l u ↦ hermiteEdgeAvoidingBridgeIicLaw a T p.1 p.2)
      (atTop ×ˢ 𝓝 p₀) (𝓝 (((brownianAvoidingBridgeFamilyKernel (√2) hT p₀).toProbabilityMeasure).map
        (fun f i ↦ (f i).restrict (Iic T)))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  obtain ⟨hN,hP⟩ := tendsto_prod_iff'.mp hq
  exact tendsto_hermiteEdgeAvoidingBridgeIicLaw_along a hT (fun n ↦ (q n).1) hN
    (fun n ↦ (q n).2) p₀ hP hAccept hReg

end HalfSpaceKPZ.Polymer
