import AggarwalHuang.StieltjesCharacteristicInverse
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Strict order along the real-valued Stieltjes characteristic
-/

namespace AggarwalHuang

open Filter Set MeasureTheory Complex
open scoped Topology ComplexConjugate ENNReal

noncomputable section

theorem stieltjesTransform_sub_eq_resolvent_product
    (μ : Measure ℝ) {w₁ w₂ : ℂ}
    (h₁ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₁ ≠ 0) (h₂ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₂ ≠ 0)
    (hI₁ : Integrable (fun x : ℝ => ((x:ℂ)-w₁)⁻¹) μ)
    (hI₂ : Integrable (fun x : ℝ => ((x:ℂ)-w₂)⁻¹) μ) :
    stieltjesTransform μ w₂-stieltjesTransform μ w₁ =
      (w₂-w₁)*(∫ x, ((x:ℂ)-w₁)⁻¹*((x:ℂ)-w₂)⁻¹ ∂μ) := by
  simp only [stieltjesTransform,stieltjesPowerIntegral,stieltjesPowerIntegrand,pow_one]
  rw [← integral_sub hI₂ hI₁,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h₁,h₂] with x ha hb
  field_simp [ha,hb]
  ring

theorem re_stieltjesCharacteristic_lt_of_im_eq_of_re_lt
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {w₁ w₂ : ℂ} (hOrder : w₁.re < w₂.re)
    (h₁ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₁ ≠ 0) (h₂ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₂ ≠ 0)
    (hI₁ : Integrable (fun x : ℝ => ‖((x:ℂ)-w₁)⁻¹‖^2) μ)
    (hI₂ : Integrable (fun x : ℝ => ‖((x:ℂ)-w₂)⁻¹‖^2) μ)
    (hJ₁ : τ*(∫ x, ‖((x:ℂ)-w₁)⁻¹‖^2 ∂μ) ≤ 1)
    (hJ₂ : τ*(∫ x, ‖((x:ℂ)-w₂)⁻¹‖^2 ∂μ) ≤ 1)
    (hR : (stieltjesCharacteristic μ τ w₂).im = (stieltjesCharacteristic μ τ w₁).im) :
    (stieltjesCharacteristic μ τ w₁).re < (stieltjesCharacteristic μ τ w₂).re := by
  let a (x : ℝ) : ℂ := ((x:ℂ)-w₁)⁻¹
  let b (x : ℝ) : ℂ := ((x:ℂ)-w₂)⁻¹
  let c (x : ℝ) : ℂ := a x* b x
  let J := ∫ x, c x ∂μ
  let A := ∫ x, ‖a x‖^2 ∂μ
  let B := ∫ x, ‖b x‖^2 ∂μ
  let d := w₂-w₁
  have hMa : Measurable a := (Complex.continuous_ofReal.sub continuous_const).measurable.inv
  have hMb : Measurable b := (Complex.continuous_ofReal.sub continuous_const).measurable.inv
  have hA : MemLp a 2 μ := (memLp_two_iff_integrable_sq_norm hMa.aestronglyMeasurable).mpr hI₁
  have hB : MemLp b 2 μ := (memLp_two_iff_integrable_sq_norm hMb.aestronglyMeasurable).mpr hI₂
  have hP : Integrable c μ := hA.integrable_mul hB
  let g (x : ℝ) : ℝ := ‖a x-conj (b x)‖^2
  have hg (x : ℝ) : g x = ‖a x‖^2+‖b x‖^2-2*(c x).re := by
    dsimp only [g,c]
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_conj,Complex.conj_conj,
      ← Complex.sq_norm,← Complex.sq_norm]
  have hAI : Integrable (fun x => ‖a x‖^2) μ := hI₁
  have hBI : Integrable (fun x => ‖b x‖^2) μ := hI₂
  have hCI : Integrable (fun x => (c x).re) μ := hP.re
  have hgI : Integrable g μ := by
    rw [show g = (fun x => ‖a x‖^2+‖b x‖^2-2*(c x).re) from funext hg]
    exact (hAI.add hBI).sub (hCI.const_mul _)
  have hgP : ∀ᵐ x ∂μ, 0 < g x := by
    filter_upwards with x
    apply pow_pos
    apply norm_pos_iff.mpr
    rw [sub_ne_zero]
    intro he
    have h := congrArg Inv.inv he
    change (((x:ℂ)-w₁)⁻¹)⁻¹ = (conj (((x:ℂ)-w₂)⁻¹))⁻¹ at h
    rw [← map_inv₀,inv_inv,inv_inv,map_sub,conj_ofReal] at h
    have hRe := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at hRe
    linarith only [hRe,hOrder]
  have hSupp : Function.support g =ᵐ[μ] univ := by
    filter_upwards [hgP] with x hx
    exact ⟨fun _ => mem_univ x, fun _ => hx.ne'⟩
  have hIntPos : 0 < ∫ x, g x ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae (hgP.mono fun _ hx => hx.le) hgI).mpr
      (by rw [measure_congr hSupp]; exact Measure.measure_univ_pos.mpr hμ)
  have hRealJ : (∫ x, (c x).re ∂μ) = J.re := integral_re hP
  have hIntEq : (∫ x, g x ∂μ) = A+B-2*J.re := by
    simp_rw [hg]
    have hAdd : Integrable (fun x => ‖a x‖^2+‖b x‖^2) μ := hAI.add hBI
    rw [integral_sub hAdd (hCI.const_mul _),integral_const_mul,hRealJ,integral_add hAI hBI]
  rw [hIntEq] at hIntPos
  have hP' : 0 < (1-(τ:ℂ)*J).re := by
    rw [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    have he := mul_pos hτ hIntPos
    change τ*A ≤ 1 at hJ₁
    change τ*B ≤ 1 at hJ₂
    nlinarith only [hJ₁,hJ₂,he]
  have hResolvent :
      stieltjesTransform μ w₂-stieltjesTransform μ w₁ = d*J := by
    have haI := hA.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
    have hbI := hB.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
    exact stieltjesTransform_sub_eq_resolvent_product μ h₁ h₂ haI hbI
  have hDiff : stieltjesCharacteristic μ τ w₂-stieltjesCharacteristic μ τ w₁ =
      d*(1-(τ:ℂ)*J) := by
    unfold stieltjesCharacteristic
    have h := congrArg (fun z => (τ:ℂ)*z) hResolvent
    dsimp only [d] at h ⊢
    linear_combination -h
  have hD : 0 < d.re := by dsimp only [d]; rw [Complex.sub_re]; exact sub_pos.mpr hOrder
  have hNorm : 0 < Complex.normSq d := Complex.normSq_pos.mpr
    (fun he => hD.ne' (by rw [he,Complex.zero_re]))
  have h := congrArg (fun z : ℂ => (z*conj d).re) hDiff
  change ((stieltjesCharacteristic μ τ w₂-stieltjesCharacteristic μ τ w₁)*conj d).re =
    (d*(1-(τ:ℂ)*J)*conj d).re at h
  rw [mul_comm d (1-(τ:ℂ)*J), mul_assoc,Complex.mul_conj] at h
  simp only [Complex.sub_im,hR,Complex.sub_re,Complex.conj_re,sub_self,zero_mul,sub_zero,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero] at h
  have hProd : 0 < ((stieltjesCharacteristic μ τ w₂).re-(stieltjesCharacteristic μ τ w₁).re)*d.re := by
    rw [h]
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using mul_pos hP' hNorm
  exact sub_pos.mp (pos_of_mul_pos_left hProd hD.le)

theorem re_stieltjesCharacteristic_lt_of_re_lt
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {w₁ w₂ : ℂ} (hOrder : w₁.re < w₂.re)
    (h₁ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₁ ≠ 0) (h₂ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₂ ≠ 0)
    (hI₁ : Integrable (fun x : ℝ => ‖((x:ℂ)-w₁)⁻¹‖^2) μ)
    (hI₂ : Integrable (fun x : ℝ => ‖((x:ℂ)-w₂)⁻¹‖^2) μ)
    (hJ₁ : τ*(∫ x, ‖((x:ℂ)-w₁)⁻¹‖^2 ∂μ) ≤ 1)
    (hJ₂ : τ*(∫ x, ‖((x:ℂ)-w₂)⁻¹‖^2 ∂μ) ≤ 1)
    (hR₁ : (stieltjesCharacteristic μ τ w₁).im = 0)
    (hR₂ : (stieltjesCharacteristic μ τ w₂).im = 0) :
    (stieltjesCharacteristic μ τ w₁).re < (stieltjesCharacteristic μ τ w₂).re :=
  re_stieltjesCharacteristic_lt_of_im_eq_of_re_lt μ hμ hτ hOrder h₁ h₂ hI₁ hI₂ hJ₁ hJ₂
    (hR₂.trans hR₁.symm)

end

end AggarwalHuang
