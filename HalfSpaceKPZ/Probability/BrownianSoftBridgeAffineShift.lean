module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeWindowKernel
public import HalfSpaceKPZ.Probability.BrownianBridgeSoftScaling

/-! # A common affine shift of the whole soft bridge window -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

/-- Add the same affine function to every rank of a bridge family. -/
@[expose] def affineBrownianBridgeFamily (n : ℕ) (d e : ℝ) (f : BrownianBridgeFamily n) :
    BrownianBridgeFamily n := fun i ↦ scaledAffineBridgePath 1 d e (f i)

theorem measurable_affineBrownianBridgeFamily (n : ℕ) (d e : ℝ) :
    Measurable (affineBrownianBridgeFamily n d e) := Measurable.of_eval fun i ↦
  (measurable_scaledAffineBridgePath 1 d e).comp (measurable_pi_apply i)

theorem scaledAffineBridgePath_one_apply (d e : ℝ) (f : C(ℝ≥0,ℝ)) (s : ℝ≥0) :
    scaledAffineBridgePath 1 d e f s = f s+d+e*(s:ℝ) := by
  simp [scaledAffineBridgePath]

/-- A common affine shift leaves every nearest-neighbor potential difference
unchanged, including on the entire integration window. -/
theorem brownianSoftBridgeChainWeight_affine {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (d e : ℝ) (f : BrownianBridgeFamily (n+1)) :
    brownianSoftBridgeChainWeight T H (affineBrownianBridgeFamily (n+1) d e f) =
      brownianSoftBridgeChainWeight T H f := by
  unfold brownianSoftBridgeChainWeight consecutiveGridProduct
  apply Finset.prod_congr rfl
  intro j _
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  simp only [affineBrownianBridgeFamily,scaledAffineBridgePath_one_apply,add_sub_add_right_eq_sub]

/-- The affine shift commutes with the normalized Gibbs tilt and shifts
only the two endpoint vectors of the reference bridges. -/
theorem map_affineBrownianBridgeFamily_brownianSoftBridgeWindowLaw {n : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (H : C(ℝ,ℝ)) (a b : Fin (n+1) → ℝ) (d e : ℝ) :
    (brownianSoftBridgeWindowLaw T H 1 a b).map (affineBrownianBridgeFamily (n+1) d e) =
      brownianSoftBridgeWindowLaw T H 1 (fun i ↦ a i+d) (fun i ↦ b i+d+e*(T:ℝ)) := by
  let A := affineBrownianBridgeFamily (n+1) d e
  let μ := Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure 1 T (a i) (b i))
  let ν := Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure 1 T (a i+d) (b i+d+e*(T:ℝ)))
  let W := brownianSoftBridgeChainWeight (n := n) T H
  have hA : Measurable A := measurable_affineBrownianBridgeFamily _ _ _
  have hW : Measurable W := measurable_brownianSoftBridgeChainWeight T H
  have hWeight (f : BrownianBridgeFamily (n+1)) : W (A f) = W f :=
    brownianSoftBridgeChainWeight_affine T H d e f
  have hMap : μ.map A = ν := by
    unfold A μ ν affineBrownianBridgeFamily
    rw [Measure.pi_map_pi (fun i ↦ (measurable_scaledAffineBridgePath 1 d e).aemeasurable)]
    congr 1
    funext i
    have hRef (x y : ℝ) : scaledBrownianBridgePath 1 T x y = brownianBridgePath T x y := by
      funext p
      simp [scaledBrownianBridgePath]
    simpa [scaledBrownianBridgeReferenceMeasure,hRef] using
      (map_scaledAffineBridgePath_brownianBridge (c := 1) (by norm_num) hT (a i) (b i) d e)
  have hDensity : (μ.withDensity W).map A = ν.withDensity W := by
    ext S hS
    rw [Measure.map_apply hA hS,withDensity_apply _ (hA hS),withDensity_apply _ hS,
      ← hMap,Measure.restrict_map hA hS,lintegral_map hW hA]
    exact lintegral_congr (fun f ↦ (hWeight f).symm)
  have hMass : (μ.withDensity W) univ = (ν.withDensity W) univ := by
    rw [← hDensity,Measure.map_apply hA MeasurableSet.univ,preimage_univ]
  change (((μ.withDensity W) univ)⁻¹ • μ.withDensity W).map A =
    ((ν.withDensity W) univ)⁻¹ • ν.withDensity W
  rw [Measure.map_smul _ hA.aemeasurable,hDensity,hMass]

end HalfSpaceKPZ
