import AggarwalHuang.StieltjesCharacteristicOrder

/-!
# A cubic lower modulus for the real characteristic coordinate
-/

namespace AggarwalHuang

open Filter Set MeasureTheory Complex
open scoped Topology ComplexConjugate ENNReal

noncomputable section

theorem stieltjesCharacteristic_cubic_lower_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    {w₁ w₂ : ℂ} (hOrder : w₁.re < w₂.re)
    (h₁ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₁ ≠ 0) (h₂ : ∀ᵐ x : ℝ ∂μ, (x:ℂ)-w₂ ≠ 0)
    (hD₁ : ∀ᵐ x : ℝ ∂μ, ‖(x:ℂ)-w₁‖ ≤ L) (hD₂ : ∀ᵐ x : ℝ ∂μ, ‖(x:ℂ)-w₂‖ ≤ L)
    (hI₁ : Integrable (fun x : ℝ => ‖((x:ℂ)-w₁)⁻¹‖^2) μ)
    (hI₂ : Integrable (fun x : ℝ => ‖((x:ℂ)-w₂)⁻¹‖^2) μ)
    (hJ₁ : τ*(∫ x, ‖((x:ℂ)-w₁)⁻¹‖^2 ∂μ) ≤ 1)
    (hJ₂ : τ*(∫ x, ‖((x:ℂ)-w₂)⁻¹‖^2 ∂μ) ≤ 1)
    (hR : (stieltjesCharacteristic μ τ w₂).im = (stieltjesCharacteristic μ τ w₁).im) :
    τ*μ.real univ*(w₂.re-w₁.re)^3 ≤
      2*L^4*((stieltjesCharacteristic μ τ w₂).re-(stieltjesCharacteristic μ τ w₁).re) := by
  let a (x : ℝ) : ℂ := ((x:ℂ)-w₁)⁻¹
  let b (x : ℝ) : ℂ := ((x:ℂ)-w₂)⁻¹
  let c (x : ℝ) : ℂ := a x*b x
  let J := ∫ x, c x ∂μ
  let A := ∫ x, ‖a x‖^2 ∂μ
  let B := ∫ x, ‖b x‖^2 ∂μ
  let d := w₂-w₁
  let g (x : ℝ) : ℝ := ‖a x-conj (b x)‖^2
  have hMa : Measurable a := (Complex.continuous_ofReal.sub continuous_const).measurable.inv
  have hMb : Measurable b := (Complex.continuous_ofReal.sub continuous_const).measurable.inv
  have hA : MemLp a 2 μ := (memLp_two_iff_integrable_sq_norm hMa.aestronglyMeasurable).mpr hI₁
  have hB : MemLp b 2 μ := (memLp_two_iff_integrable_sq_norm hMb.aestronglyMeasurable).mpr hI₂
  have hP : Integrable c μ := hA.integrable_mul hB
  have hAI : Integrable (fun x => ‖a x‖^2) μ := hI₁
  have hBI : Integrable (fun x => ‖b x‖^2) μ := hI₂
  have hCI : Integrable (fun x => (c x).re) μ := hP.re
  have hg (x : ℝ) : g x = ‖a x‖^2+‖b x‖^2-2*(c x).re := by
    dsimp only [g,c]
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_conj,Complex.conj_conj,
      ← Complex.sq_norm,← Complex.sq_norm]
  have hgI : Integrable g μ := by
    rw [show g = (fun x : ℝ => ‖a x‖^2+‖b x‖^2-2*(c x).re) from funext hg]
    exact (hI₁.add hI₂).sub (hP.re.const_mul _)
  have hIntEq : (∫ x, g x ∂μ) = A+B-2*J.re := by
    simp_rw [hg]
    have hAdd : Integrable (fun x => ‖a x‖^2+‖b x‖^2) μ := hAI.add hBI
    have hRealJ : (∫ x, (c x).re ∂μ) = J.re := integral_re hP
    rw [integral_sub hAdd (hCI.const_mul _),integral_const_mul,hRealJ,integral_add hAI hBI]
  have hIntLower : μ.real univ*(w₂.re-w₁.re)^2/L^4 ≤ ∫ x, g x ∂μ := by
    have hPoint : ∀ᵐ x ∂μ, (w₂.re-w₁.re)^2/L^4 ≤ g x := by
      filter_upwards [h₁,h₂,hD₁,hD₂] with x hx₁ hx₂ hd₁ hd₂
      have hConj : conj ((x:ℂ)-w₂) ≠ 0 := by simpa only [map_ne_zero] using hx₂
      have hAlg : w₁-conj w₂ = (a x-conj (b x))*(((x:ℂ)-w₁)*conj ((x:ℂ)-w₂)) := by
        dsimp only [a,b]
        rw [map_inv₀]
        field_simp [hx₁,hConj]
        simp only [map_sub,Complex.conj_ofReal]
        ring
      have hNorm : ‖w₁-conj w₂‖ ≤ ‖a x-conj (b x)‖*L^2 := by
        rw [hAlg,norm_mul,norm_mul,Complex.norm_conj,pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hd₁ hd₂ (norm_nonneg _) hL.le) (norm_nonneg _)
      have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
      have hReal : (w₂.re-w₁.re)^2 ≤ ‖w₁-conj w₂‖^2 := by
        rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.conj_re]
        nlinarith only [sq_nonneg (w₁-conj w₂).im]
      apply (div_le_iff₀ (pow_pos hL 4)).mpr
      dsimp only [g]
      nlinarith only [hSq,hReal]
    have h := integral_mono_ae (integrable_const ((w₂.re-w₁.re)^2/L^4)) hgI hPoint
    simpa only [integral_const,smul_eq_mul,mul_div_assoc] using h
  have hRealLower : τ/2*(∫ x, g x ∂μ) ≤ (1-(τ:ℂ)*J).re := by
    rw [hIntEq,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    change τ*A ≤ 1 at hJ₁
    change τ*B ≤ 1 at hJ₂
    nlinarith only [hJ₁,hJ₂]
  have hResolvent : stieltjesTransform μ w₂-stieltjesTransform μ w₁ = d*J :=
    stieltjesTransform_sub_eq_resolvent_product μ h₁ h₂
      (hA.integrable one_le_two) (hB.integrable one_le_two)
  have hDiff : stieltjesCharacteristic μ τ w₂-stieltjesCharacteristic μ τ w₁ =
      d*(1-(τ:ℂ)*J) := by
    unfold stieltjesCharacteristic
    have h := congrArg (fun z : ℂ => (τ:ℂ)*z) hResolvent
    dsimp only [d] at h ⊢
    linear_combination -h
  have hEq := congrArg (fun z : ℂ => (z*conj d).re) hDiff
  change ((stieltjesCharacteristic μ τ w₂-stieltjesCharacteristic μ τ w₁)*conj d).re =
    (d*(1-(τ:ℂ)*J)*conj d).re at hEq
  rw [mul_comm d (1-(τ:ℂ)*J),mul_assoc,Complex.mul_conj] at hEq
  simp only [Complex.sub_im,hR,Complex.sub_re,Complex.conj_re,sub_self,zero_mul,sub_zero,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero] at hEq
  have hEq' : ((stieltjesCharacteristic μ τ w₂).re-(stieltjesCharacteristic μ τ w₁).re)*
      (w₂.re-w₁.re) = (1-(τ:ℂ)*J).re*Complex.normSq d := by
    simpa only [d,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hEq
  have hNonneg : 0 ≤ (1-(τ:ℂ)*J).re :=
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)).trans hRealLower
  have hNorm : (w₂.re-w₁.re)^2 ≤ Complex.normSq d := by
    rw [Complex.normSq_apply]
    dsimp only [d]
    simp only [Complex.sub_re,Complex.sub_im]
    nlinarith only [sq_nonneg (w₂.im-w₁.im)]
  have hMul := mul_le_mul_of_nonneg_right hNorm hNonneg
  have hLower := mul_le_mul_of_nonneg_left hIntLower (show 0 ≤ τ/2 from by positivity)
  have hLower₂ := mul_le_mul_of_nonneg_left (hLower.trans hRealLower)
    (sq_nonneg (w₂.re-w₁.re))
  rw [mul_comm (Complex.normSq d) ((1-(τ:ℂ)*J).re),← hEq'] at hMul
  have hFinal := hLower₂.trans hMul
  have hOrder' : 0 < w₂.re-w₁.re := sub_pos.mpr hOrder
  have hScaled := mul_le_mul_of_nonneg_left hFinal (show 0 ≤ 2*L^4 by positivity)
  field_simp [hL.ne'] at hScaled
  nlinarith only [hScaled]

end
end AggarwalHuang
