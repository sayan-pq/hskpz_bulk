import AggarwalHuang.DysonFreeConvolutionPhase
import AggarwalHuang.FreeConvolutionClassicalLocations
import AggarwalHuang.GUECountConcentration

/-!
# Positive saddle height at every empirical semicircle-convolution mid-quantile
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

theorem im_finiteDysonPhase_ofReal_eq_count {n : ℕ} (x : Fin n → ℝ) (t y u : ℝ) :
    (finiteDysonPhase t y x (u:ℂ)).im = Real.pi*(gueCountAbove u x:ℝ) := by
  have hQ : ((u:ℂ)-(y:ℂ))^2/((2*t:ℝ):ℂ) = (((u-y)^2/(2*t):ℝ):ℂ) := by push_cast; rfl
  unfold finiteDysonPhase
  rw [Complex.add_im,hQ,Complex.ofReal_im,zero_add,← Complex.imCLM_apply,map_sum]
  unfold gueCountAbove
  simp only [Complex.imCLM_apply,Complex.log_im,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.ofReal_sub]
  by_cases hi : u < x i
  · rw [if_pos hi,Complex.arg_ofReal_of_neg (sub_neg.mpr hi),mul_one]
  · rw [if_neg hi,Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr (le_of_not_gt hi)),mul_zero]

theorem dyson_midquantile_subordination_im_pos {m : ℕ} (x : Fin (m+1) → ℝ)
    {t R : ℝ} (ht : 0 < t) (hR : ∀ i, |x i| ≤ R) (i : Fin (m+1)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
    0 < (stieltjesSubordination μ hμ hτ (q:ℂ)).im := by
  intro μ hμ hτ ν q
  have hN := criticalCount_pos m
  have hSupport := ae_bound_dysonEmpiricalLaw hR
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hSupport
  letI : NullSingletonClass ν := noAtoms_semicircleFreeConvolutionMeasure μ hμ hτ
  have hLevel : ((i.val:ℝ)+1/2)/criticalCount m < μ.real univ := by
    rw [show μ.real univ = 1 by simp [μ]]
    apply (div_lt_one hN).mpr
    have hi : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    dsimp only [criticalCount]
    linarith only [hi]
  have hTail := semicircleFreeConvolutionMeasure_quantile_tail μ hμ hτ hSupport
    (div_pos (by positivity : 0 < (i.val:ℝ)+1/2) hN) hLevel
  change ν.real (Ici q) = ((i.val:ℝ)+1/2)/criticalCount m at hTail
  have hTail' : ν.real (Ioi q) = ((i.val:ℝ)+1/2)/criticalCount m := by
    rw [← hTail]
    change (ν (Ioi q)).toReal = (ν (Ici q)).toReal
    rw [measure_congr (Ioi_ae_eq_Ici (μ := ν) (a := q))]
  let w := stieltjesSubordination μ hμ hτ (q:ℂ)
  have hw : 0 ≤ w.im := by
    change 0 ≤ (stieltjesSubordination μ hμ hτ (q:ℂ)).im
    rw [stieltjesSubordination,if_neg (by simp)]
    simpa only [stieltjesBoundaryPoint,stieltjesSpectralPoint_im] using
      stieltjesVerticalRoot_nonneg μ (t*criticalCount m)⁻¹ (stieltjesSubordinationReal μ hμ hτ (q:ℂ))
  by_contra! hBad
  have hw₀ : w.im = 0 := le_antisymm hBad hw
  have hwReal : w = (w.re:ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hw₀)
  have hPhase := im_finiteDysonPhase_eq_semicircleConvolution_tail x ht hR q
  change (finiteDysonPhase t q x w).im = Real.pi*criticalCount m*ν.real (Ioi q) at hPhase
  rw [hwReal,im_finiteDysonPhase_ofReal_eq_count,hTail',mul_assoc,mul_div_cancel₀ _ hN.ne'] at hPhase
  have hCount : (gueCountAbove w.re x:ℝ) = (i.val:ℝ)+1/2 := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    nlinarith only [hPhase]
  have hInt : 2*gueCountAbove w.re x = 2*i.val+1 := by
    exact_mod_cast (show (2:ℝ)*(gueCountAbove w.re x:ℝ) = 2*(i.val:ℝ)+1 by linarith only [hCount])
  omega

theorem dyson_midquantile_density_pos {m : ℕ} (x : Fin (m+1) → ℝ)
    {t R : ℝ} (ht : 0 < t) (hR : ∀ i, |x i| ≤ R) (i : Fin (m+1)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
    0 < semicircleConvolutionDensity μ hμ hτ q := by
  intro μ hμ hτ ν q
  have hPos := dyson_midquantile_subordination_im_pos x ht hR i
  change 0 < (stieltjesSubordination μ hμ hτ (q:ℂ)).im at hPos
  unfold semicircleConvolutionDensity
  rw [im_semicircleSubordinationTransform_ofReal]
  exact div_pos (div_pos hPos hτ) Real.pi_pos

end
end AggarwalHuang
