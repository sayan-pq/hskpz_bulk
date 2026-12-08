import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # A finite core integral of a weighted reflected primitive boundary -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem reflected_primitive_core_boundary_integrable_integral_norm_le
    {R M B : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (f : ℂ → ℂ) (hf : Measurable f) (Z : ℝ → ℂ) (hZ : Measurable Z)
    (c : ℝ → ℂ) (hc : AEStronglyMeasurable c ((volume : Measure ℝ).restrict (Icc (-R) R)))
    (w : ℂ) (hCBound : ∀ r ∈ Icc (-R) R,‖c r‖ ≤ M)
    (hFirst : ∀ r ∈ Icc (-R) R,c r ≠ 0 → R*‖f (w-Z r)‖ ≤ B)
    (hSecond : ∀ r ∈ Icc (-R) R,c r ≠ 0 → R*‖f (w-conj (Z r))‖ ≤ B) :
    let A := fun r => (c r*f (w-Z r)-conj (c r)*f (w-conj (Z r))).re
    IntegrableOn A (Icc (-R) R) volume ∧
      (∫ r in Icc (-R) R,‖A r‖) ≤ 4*M*B := by
  intro A
  have hCM := hc.aemeasurable
  have hRaw : AEMeasurable (fun r => c r*f (w-Z r)-conj (c r)*f (w-conj (Z r)))
      ((volume : Measure ℝ).restrict (Icc (-R) R)) :=
    (hCM.mul (hf.comp_aemeasurable (measurable_const.sub hZ).aemeasurable)).sub
      ((Complex.continuous_conj.measurable.comp_aemeasurable hCM).mul
        (hf.comp_aemeasurable (measurable_const.sub (Complex.continuous_conj.measurable.comp hZ)).aemeasurable))
  have hAM : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc (-R) R)) :=
    (Complex.measurable_re.comp_aemeasurable hRaw).aestronglyMeasurable
  have hDom (r : ℝ) (hr : r ∈ Icc (-R) R) : ‖A r‖ ≤ (2*M*B)/R := by
    by_cases hZero : c r=0
    · simp only [A,hZero,map_zero,zero_mul,sub_zero,Complex.zero_re,norm_zero]
      positivity
    · have hTri := (Complex.abs_re_le_norm (c r*f (w-Z r)-conj (c r)*f (w-conj (Z r)))).trans
        (norm_sub_le _ _)
      simp only [norm_mul,norm_conj] at hTri
      have hBound₁ := hFirst r hr hZero
      have hBound₂ := hSecond r hr hZero
      have hSum := mul_le_mul_of_nonneg_left (by linarith only [hBound₁,hBound₂] :
        R*(‖f (w-Z r)‖+‖f (w-conj (Z r))‖) ≤ 2*B) (norm_nonneg (c r))
      have hMScaled := mul_le_mul_of_nonneg_right (hCBound r hr) (by positivity : 0 ≤ 2*B)
      change |(c r*f (w-Z r)-conj (c r)*f (w-conj (Z r))).re| ≤ _
      apply (le_div_iff₀ hR).mpr
      have hTriScaled := mul_le_mul_of_nonneg_left hTri hR.le
      nlinarith only [hSum,hMScaled,hTriScaled]
  have hConst : IntegrableOn (fun _ : ℝ => (2*M*B)/R) (Icc (-R) R) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hI : IntegrableOn A (Icc (-R) R) volume :=
    hConst.mono' hAM ((ae_restrict_mem measurableSet_Icc).mono hDom)
  have hCompare := integral_mono_ae hI.norm hConst ((ae_restrict_mem measurableSet_Icc).mono hDom)
  have hExact : (∫ _ : ℝ in Icc (-R) R,(2*M*B)/R)=4*M*B := by
    rw [integral_const]
    simp only [measureReal_restrict_apply MeasurableSet.univ,univ_inter,
      Real.volume_real_Icc_of_le (neg_le_self hR.le),smul_eq_mul]
    field_simp
    ring
  exact ⟨hI,hCompare.trans_eq hExact⟩

end
end AggarwalHuang
