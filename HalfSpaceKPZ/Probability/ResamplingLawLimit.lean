module

public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
import HalfSpaceKPZ.Probability.ProductLawTests
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # A weak limit of exterior-interior resampling identities -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction NNReal Topology

namespace HalfSpaceKPZ

section Tests

variable {X E Y : Type*} [MeasurableSpace X] [TopologicalSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [OpensMeasurableSpace (E × Y)]

/-- The separated real-valued test identity follows from the joint law
of the exterior and its conditional resampling. -/
theorem integral_product_test_of_map_eq_compProd {μ : Measure X} [IsFiniteMeasure μ]
    {A : X → E} (mA : Measurable A) {I : X → Y} (mI : Measurable I)
    {κ : Kernel E Y} [IsMarkovKernel κ]
    (h : μ.map (fun x ↦ (A x,I x)) = (μ.map A).compProd κ)
    (g : E →ᵇ ℝ) (φ : Y →ᵇ ℝ) :
    (∫ x, g (A x)*φ (I x) ∂μ) = ∫ x, g (A x)*(∫ y, φ y ∂κ (A x)) ∂μ := by
  let F : E × Y →ᵇ ℝ := g.compContinuous ⟨Prod.fst,continuous_fst⟩ *
    φ.compContinuous ⟨Prod.snd,continuous_snd⟩
  have mF : Measurable (fun p : E × Y ↦ F p) := F.measurable
  change (∫ x, F (A x,I x) ∂μ) = _
  rw [← integral_map (mA.prodMk mI).aemeasurable mF.aestronglyMeasurable,h,
    Measure.integral_compProd (F.integrable _)]
  simp only [F,mul_apply,BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk,integral_const_mul]
  have mOuter : Measurable (fun e ↦ g e * ∫ y, φ y ∂κ e) :=
    g.measurable.mul (φ.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  exact integral_map mA.aemeasurable mOuter.aestronglyMeasurable

end Tests

/-- A joint exterior and interior resampling law passes to the weak
limit if the sampling kernels converge jointly at almost every limiting
configuration. The exterior may be any continuous readout of that configuration. -/
theorem map_eq_compProd_of_ae_varying_kernel
    {X E Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [HasOuterApproxClosed Y] [OpensMeasurableSpace (E × Y)]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {A : X → E} (hA : Continuous A)
    {I : X → Y} (hI : Continuous I) (κ : ℕ → Kernel E Y) (κ₀ : Kernel E Y)
    [∀ n, IsMarkovKernel (κ n)] [IsMarkovKernel κ₀]
    (hκ : ∀ᵐ x ∂μ.toMeasure,
      Tendsto (fun p : ℕ × X ↦ ((κ p.1 (A p.2)).toProbabilityMeasure))
        (atTop ×ˢ 𝓝 x) (𝓝 ((κ₀ (A x)).toProbabilityMeasure)))
    (hResample : ∀ᶠ n in atTop, (μs n).toMeasure.map (fun x ↦ (A x,I x)) =
      ((μs n).toMeasure.map A).compProd (κ n)) :
    μ.toMeasure.map (fun x ↦ (A x,I x)) = (μ.toMeasure.map A).compProd κ₀ := by
  apply measure_eq_of_lintegral_productTests
  intro g φ
  have lip : LipschitzWith 1 ((↑) : ℝ≥0 → ℝ) := NNReal.isometry_coe.lipschitzWith
  let G : E →ᵇ ℝ := BoundedContinuousFunction.comp _ lip g
  let Φ : Y →ᵇ ℝ := BoundedContinuousFunction.comp _ lip φ
  let W : E × Y →ᵇ ℝ≥0 := g.compContinuous ⟨Prod.fst,continuous_fst⟩ *
    φ.compContinuous ⟨Prod.snd,continuous_snd⟩
  let L := μ.toMeasure.map (fun x ↦ (A x,I x))
  let R := (μ.toMeasure.map A).compProd κ₀
  have mInt (k : Kernel E Y) [IsMarkovKernel k] : Measurable (fun e ↦ ∫ y, Φ y ∂k e) :=
    (Φ.measurable.stronglyMeasurable.integral_kernel (κ := k)).measurable
  have hLimit := integral_resampling_eq_of_ae_varying_continuous hμ hI
    (G.compContinuous ⟨A,hA⟩) Φ (fun n x ↦ (κ n (A x)).toProbabilityMeasure)
    (fun x ↦ (κ₀ (A x)).toProbabilityMeasure)
    (fun n ↦ (mInt (κ n)).comp hA.measurable)
    ((mInt κ₀).comp hA.measurable) hκ
    (hResample.mono fun n hn ↦ integral_product_test_of_map_eq_compProd hA.measurable hI.measurable hn G Φ)
  have hInt : (∫ p, (W p : ℝ) ∂L) = ∫ p, (W p : ℝ) ∂R := by
    let F : E × Y →ᵇ ℝ := G.compContinuous ⟨Prod.fst,continuous_fst⟩ *
      Φ.compContinuous ⟨Prod.snd,continuous_snd⟩
    have hF (p : E × Y) : (W p : ℝ) = F p := by
      simp only [F,W,G,Φ,mul_apply,
        BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk,
        BoundedContinuousFunction.comp_apply,NNReal.coe_mul]
    simp only [hF]
    rw [show (∫ p, F p ∂L) = ∫ x, F (A x,I x) ∂μ.toMeasure from
      integral_map (hA.measurable.prodMk hI.measurable).aemeasurable F.measurable.aestronglyMeasurable,
      Measure.integral_compProd (F.integrable R)]
    simp only [F,mul_apply,BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk,integral_const_mul]
    have mOuter : Measurable (fun e ↦ G e * ∫ y, Φ y ∂κ₀ e) := G.measurable.mul (mInt κ₀)
    rw [integral_map hA.measurable.aemeasurable mOuter.aestronglyMeasurable]
    exact hLimit
  have hLtop := W.lintegral_lt_top_of_nnreal L
  have hRtop := W.lintegral_lt_top_of_nnreal R
  change (∫⁻ p, ↑(W p) ∂L) = ∫⁻ p, ↑(W p) ∂R
  apply ENNReal.toReal_eq_toReal_iff' hLtop.ne hRtop.ne |>.mp
  simpa only [W.toReal_lintegral_coe_eq_integral] using hInt

end HalfSpaceKPZ
