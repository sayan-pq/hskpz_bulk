import AggarwalHuang.DysonOrientedAffineNativeArc

/-! # An oriented affine interval change preserves the genuine absolute contour mass -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem intervalIntegrable_affineInterval_native_pullback
    {a b c d : ℝ} (hab : a ≠ b) (hcd : c < d) (F : ℝ → ℂ)
    (hF : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun q => (((b-a)/(d-c):ℝ):ℂ)*F (affineIntervalParameter a b c d q)) volume c d := by
  let k := (b-a)/(d-c)
  let ℓ := a-k*c
  have hk : k ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd.ne')
  have hL : a/k-ℓ/k=c := by dsimp only [ℓ];field_simp [hk];ring
  have hR : b/k-ℓ/k=d := by
    dsimp only [k,ℓ]
    field_simp [sub_ne_zero.mpr hab.symm,sub_ne_zero.mpr hcd.ne']
    ring
  have hI := (hF.comp_mul_left (c := k)).comp_add_right (ℓ/k)
  rw [hL,hR] at hI
  apply (hI.const_mul (k:ℂ)).congr
  intro q _
  have hArg : k*(q+ℓ/k)=affineIntervalParameter a b c d q := by
    calc
      _ = k*q+ℓ := by field_simp [hk]
      _ = _ := by dsimp only [affineIntervalParameter,k,ℓ];ring
  exact congrArg (fun y => (k:ℂ)*F y) hArg

theorem integral_norm_affineInterval_native_pullback
    {a b c d : ℝ} (hab : a ≠ b) (hcd : c < d) (F : ℝ → ℂ) :
    (∫ q in c..d,‖(((b-a)/(d-c):ℝ):ℂ)*F (affineIntervalParameter a b c d q)‖)=
      ∫ y in min a b..max a b,‖F y‖ := by
  let k := (b-a)/(d-c)
  let ℓ := a-k*c
  have hk : k ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd.ne')
  have hArg (q : ℝ) : affineIntervalParameter a b c d q=k*q+ℓ := by
    dsimp only [affineIntervalParameter,k,ℓ]
    ring
  have hL : k*c+ℓ=a := by dsimp only [ℓ];ring
  have hR : k*d+ℓ=b := by
    dsimp only [k,ℓ]
    field_simp [sub_ne_zero.mpr hcd.ne']
    ring
  simp_rw [hArg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [intervalIntegral.integral_const_mul]
  have hSub := intervalIntegral.integral_comp_mul_add (a := c) (b := d) (fun y => ‖F y‖) hk ℓ
  rw [hL,hR,smul_eq_mul] at hSub
  change |k| * (∫ q in c..d,‖F (k*q+ℓ)‖)=_
  rw [hSub]
  by_cases hAB : a ≤ b
  · have hkPos : 0 < k := div_pos (sub_pos.mpr (lt_of_le_of_ne hAB hab)) (sub_pos.mpr hcd)
    rw [abs_of_pos hkPos,←mul_assoc,mul_inv_cancel₀ hk,one_mul,min_eq_left hAB,max_eq_right hAB]
  · have hBA : b ≤ a := le_of_not_ge hAB
    have hkNeg : k < 0 := div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hAB)) (sub_pos.mpr hcd)
    rw [abs_of_neg hkNeg,←mul_assoc,neg_mul, mul_inv_cancel₀ hk,neg_one_mul,
      min_eq_right hBA,max_eq_left hBA,intervalIntegral.integral_symm]
    ring

end
end AggarwalHuang
