import AggarwalHuang.DysonMidquantileSharpHeight

/-!
# Exact phase-gradient defects at arbitrary complex points

The imaginary phase differs from its integer real-axis count by a
real-gradient term and the explicit argument-drift sum.  The
imaginary gradient is the height-mass defect.  Neither formula uses
stationarity, a mass equation, or source support assumptions.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

theorem re_finiteDysonPhase_gradient_eq_first {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (w : ℂ) :
    ((w-(E:ℂ))/(t:ℂ)+∑ i,(w-(x i:ℂ))⁻¹).re=
      (w.re-E)/t+dysonHeightFirst x w.re w.im := by
  have hD (i : Fin n) : normSq (w-(x i:ℂ))=dysonDistanceSq (w.re-x i) w.im := by
    simp only [normSq_apply,sub_re,ofReal_re,sub_im,ofReal_im,sub_zero,dysonDistanceSq,pow_two]
  have hSum : (∑ i,(w-(x i:ℂ))⁻¹).re=dysonHeightFirst x w.re w.im := by
    rw [←reCLM_apply,map_sum]
    simp_rw [reCLM_apply,inv_re,hD,sub_re,ofReal_re]
    rfl
  rw [add_re,div_ofReal_re,sub_re,ofReal_re,hSum]

theorem im_finiteDysonPhase_gradient_eq_mass_defect {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (w : ℂ) :
    ((w-(E:ℂ))/(t:ℂ)+∑ i,(w-(x i:ℂ))⁻¹).im=
      w.im*(t⁻¹-dysonHeightMass x w.re w.im) := by
  have hD (i : Fin n) : normSq (w-(x i:ℂ))=dysonDistanceSq (w.re-x i) w.im := by
    simp only [normSq_apply,sub_re,ofReal_re,sub_im,ofReal_im,sub_zero,dysonDistanceSq,pow_two]
  have hSum : (∑ i,(w-(x i:ℂ))⁻¹).im= -(w.im*dysonHeightMass x w.re w.im) := by
    rw [←imCLM_apply,map_sum]
    simp_rw [imCLM_apply,inv_im,hD,sub_im,ofReal_im,sub_zero,div_eq_mul_inv]
    unfold dysonHeightMass
    rw [←Finset.mul_sum,neg_mul]
  rw [add_im,div_ofReal_im,sub_im,ofReal_im,sub_zero,hSum]
  rw [div_eq_mul_inv]
  ring

/-- The exact phase-defect identity away from, as well as at, saddles.
It remains an algebraic identity at zero time and nonpositive heights. -/
theorem im_finiteDysonPhase_sub_count_eq_gradient_arg_drift_sum {n : ℕ}
    (x : Fin n → ℝ) (t E u v : ℝ) :
    let s := stieltjesSpectralPoint u v
    (finiteDysonPhase t E x s).im-Real.pi*(gueCountAbove u x:ℝ)=
      v*((s-(E:ℂ))/(t:ℂ)+∑ i,(s-(x i:ℂ))⁻¹).re+
        ∑ i,(Complex.arg (s-(x i:ℂ))-Complex.arg ((u-x i:ℝ):ℂ)-
          v*(u-x i)/dysonDistanceSq (u-x i) v) := by
  intro s
  have hQuad : (((s-(E:ℂ))^2/((2*t:ℝ):ℂ)).im)=(u-E)*v/t := by
    by_cases ht : t=0
    · simp [ht]
    · simp [s,stieltjesSpectralPoint,pow_two,Complex.div_im,Complex.normSq_ofReal]
      field_simp
      ring
  have hPhase : (finiteDysonPhase t E x s).im-Real.pi*(gueCountAbove u x:ℝ)=
      (u-E)*v/t+∑ i,(Complex.arg (s-(x i:ℂ))-Complex.arg ((u-x i:ℝ):ℂ)) := by
    have hReal := im_finiteDysonPhase_ofReal_eq_count x t E u
    have hRealQuad : ((((u:ℂ)-(E:ℂ))^2/((2*t:ℝ):ℂ)).im)=0 := by
      have he : ((u:ℂ)-(E:ℂ))^2/((2*t:ℝ):ℂ)=(((u-E)^2/(2*t):ℝ):ℂ) := by push_cast; rfl
      rw [he,ofReal_im]
    unfold finiteDysonPhase at hReal ⊢
    rw [add_im,hQuad,←imCLM_apply,map_sum]
    rw [add_im,hRealQuad,zero_add,←imCLM_apply,map_sum] at hReal
    rw [←hReal,add_sub_assoc,←Finset.sum_sub_distrib]
    simp only [imCLM_apply,Complex.log_im,←ofReal_sub]
  have hFirst : ∑ i,v*(u-x i)/dysonDistanceSq (u-x i) v=v*dysonHeightFirst x u v := by
    unfold dysonHeightFirst
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hPhase,re_finiteDysonPhase_gradient_eq_first]
  simp only [s,stieltjesSpectralPoint_re,stieltjesSpectralPoint_im]
  conv_rhs => rw [Finset.sum_sub_distrib,hFirst]
  ring

theorem re_finiteDysonPhase_gradient_spectralPoint_eq_first {n : ℕ}
    (x : Fin n → ℝ) (t E u v : ℝ) :
    let s := stieltjesSpectralPoint u v
    ((s-(E:ℂ))/(t:ℂ)+∑ i,(s-(x i:ℂ))⁻¹).re=(u-E)/t+dysonHeightFirst x u v := by
  simpa only [stieltjesSpectralPoint_re,stieltjesSpectralPoint_im] using
    re_finiteDysonPhase_gradient_eq_first x t E (stieltjesSpectralPoint u v)

theorem im_finiteDysonPhase_gradient_spectralPoint_eq_mass_defect {n : ℕ}
    (x : Fin n → ℝ) (t E u v : ℝ) :
    let s := stieltjesSpectralPoint u v
    ((s-(E:ℂ))/(t:ℂ)+∑ i,(s-(x i:ℂ))⁻¹).im=v*(t⁻¹-dysonHeightMass x u v) := by
  simpa only [stieltjesSpectralPoint_re,stieltjesSpectralPoint_im] using
    im_finiteDysonPhase_gradient_eq_mass_defect x t E (stieltjesSpectralPoint u v)

theorem re_finiteDysonPhase_gradient_spectralPoint_eq_graph_defect {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E u v : ℝ) :
    let s := stieltjesSpectralPoint u v
    ((s-(E:ℂ))/(t:ℂ)+∑ i,(s-(x i:ℂ))⁻¹).re=(dysonGraphEdge t x u v-E)/t := by
  dsimp only
  rw [re_finiteDysonPhase_gradient_spectralPoint_eq_first]
  unfold dysonGraphEdge
  field_simp [ht.ne']
  ring

end
end AggarwalHuang
