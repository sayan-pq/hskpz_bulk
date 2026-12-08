import AggarwalHuang.DysonNativeNinePieceIntegral

/-! # Joint absolute native mass controls either orientation of both contour integrals -/
namespace AggarwalHuang
open Set MeasureTheory Complex
noncomputable section

theorem norm_double_intervalIntegral_le_native_mass
    (F : ℝ × ℝ → ℂ) (a b c d : ℝ)
    (hI : Integrable F ((volume.restrict (uIcc a b)).prod (volume.restrict (uIcc c d)))) :
    ‖∫ r in a..b,∫ s in c..d,F (r,s)‖ ≤
      ∫ p,‖F p‖ ∂(volume.restrict (uIcc a b)).prod (volume.restrict (uIcc c d)) := by
  have hOrdered (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
      (hJ : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)))) :
      ‖∫ r in a..b,∫ s in c..d,F (r,s)‖ ≤
        ∫ p,‖F p‖ ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)) := by
    simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
      ←integral_Icc_eq_integral_Ioc]
    rw [←integral_prod _ hJ]
    exact norm_integral_le_integral_norm _
  by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d
  · simpa only [uIcc_of_le hab,uIcc_of_le hcd] using
      hOrdered a b c d hab hcd (by simpa only [uIcc_of_le hab,uIcc_of_le hcd] using hI)
  · have hdc : d ≤ c := le_of_not_ge hcd
    have h := hOrdered a b d c hab hdc (by simpa only [uIcc_of_le hab,uIcc_of_ge hdc] using hI)
    simpa only [intervalIntegral.integral_symm c d,intervalIntegral.integral_neg,norm_neg,
      uIcc_of_le hab,uIcc_of_ge hdc] using h
  · have hba : b ≤ a := le_of_not_ge hab
    have h := hOrdered b a c d hba hcd (by simpa only [uIcc_of_ge hba,uIcc_of_le hcd] using hI)
    simpa only [intervalIntegral.integral_symm a b,norm_neg,uIcc_of_ge hba,uIcc_of_le hcd] using h
  · have hba : b ≤ a := le_of_not_ge hab
    have hdc : d ≤ c := le_of_not_ge hcd
    have h := hOrdered b a d c hba hdc (by simpa only [uIcc_of_ge hba,uIcc_of_ge hdc] using hI)
    simpa only [intervalIntegral.integral_symm a b,intervalIntegral.integral_symm c d,
      intervalIntegral.integral_neg,norm_neg,uIcc_of_ge hba,uIcc_of_ge hdc] using h

theorem DysonContourArc.norm_double_integral_le_native_mass
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d) (K : ℂ → ℂ → ℂ)
    (hI : Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (uIcc a b)).prod (volume.restrict (uIcc c d)))) :
    ‖U.integral (fun z => V.integral (K z))‖ ≤
      ∫ p,‖dysonNativeProductKernel U V K p‖
        ∂(volume.restrict (uIcc a b)).prod (volume.restrict (uIcc c d)) := by
  have hEq : U.integral (fun z => V.integral (K z))=
      ∫ r in a..b,∫ s in c..d,dysonNativeProductKernel U V K (r,s) := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [dysonNativeProductKernel]
    ring
  rw [hEq]
  exact norm_double_intervalIntegral_le_native_mass _ _ _ _ _ hI

end
end AggarwalHuang
