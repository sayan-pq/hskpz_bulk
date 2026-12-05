module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Exterior tests of a normalized resampling event -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- A resampling identity gives the same exterior-weighted integral for the
normalized event indicator and its conditional kernel probability. -/
theorem lintegral_normalizedKernelEvent {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Ω → X} {I : Ω → Y}
    (mE : Measurable E) (mI : Measurable I) {K : Kernel X Y} [IsMarkovKernel K]
    (h : μ.map (fun ω ↦ (E ω,I ω)) = (μ.map E).compProd K)
    {V : Set Y} (mV : MeasurableSet V) {W R : X → ℝ≥0∞} (mW : Measurable W) (mR : Measurable R) :
    (∫⁻ ω, W (E ω) * (K (E ω) V / R (E ω)) ∂μ) =
      ∫⁻ ω, W (E ω) * (V.indicator (fun _ ↦ (1:ℝ≥0∞)) (I ω) / R (E ω)) ∂μ := by
  let G (p : X × Y) := W p.1 * (V.indicator (fun _ ↦ (1:ℝ≥0∞)) p.2 / R p.1)
  have mG : Measurable G :=
    (mW.comp measurable_fst).mul
      (((measurable_const.indicator mV).comp measurable_snd).div (mR.comp measurable_fst))
  change _ = ∫⁻ ω, G (E ω,I ω) ∂μ
  rw [← lintegral_map mG (mE.prodMk mI),h,Measure.lintegral_compProd mG,
    lintegral_map (mG.lintegral_kernel_prod_right' (κ := K)) mE]
  apply lintegral_congr
  intro ω
  have hG : (fun y ↦ G (E ω,y)) =
      fun y ↦ (W (E ω) * (R (E ω))⁻¹) * V.indicator (fun _ ↦ (1:ℝ≥0∞)) y := by
    funext y
    change W (E ω) * (_ / _) = _
    rw [div_eq_mul_inv,mul_comm (V.indicator (fun _ ↦ (1:ℝ≥0∞)) y),← mul_assoc]
  rw [hG,lintegral_const_mul _ (measurable_const.indicator mV),lintegral_indicator_const mV,
    one_mul,mul_assoc,mul_comm (R (E ω))⁻¹,← div_eq_mul_inv]

end HalfSpaceKPZ
