import AggarwalHuang.RealCappedReflectedPoleArc

/-! # Exact plain double-pole corners on actual native arcs with corners -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem DysonContourArc.double_plain_doublePole_integral_eq_rotated_log_corners
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d) (rot : ℂ) (hrot : rot ≠ 0)
    (hSlit : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,rot*(γ.path r-η.path s) ∈ Complex.slitPlane) :
    γ.integral (fun z => η.integral (fun w => (z-w)⁻¹^2))=
      Complex.log (rot*(γ.path b-η.path d))-Complex.log (rot*(γ.path b-η.path c))-
        Complex.log (rot*(γ.path a-η.path d))+Complex.log (rot*(γ.path a-η.path c)) := by
  have hNo (r : ℝ) (hr : r ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc c d) : η.path s ≠ γ.path r := by
    intro he
    have h := Complex.slitPlane_ne_zero (hSlit r hr s hs)
    rw [he,sub_self,mul_zero] at h
    exact h rfl
  let f : ℂ → ℂ := fun z => (z-η.path d)⁻¹-(z-η.path c)⁻¹
  have hEq : γ.integral (fun z => η.integral (fun w => (z-w)⁻¹^2))=γ.integral f := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hab] at hr
    change γ.velocity r*η.integral (fun w => (γ.path r-w)⁻¹^2)=γ.velocity r*f (γ.path r)
    rw [η.doublePole_integral_eq_inverse_endpoints hcd (γ.path r) (hNo r hr)]
    dsimp only [f]
    rw [show η.path c-γ.path r=-(γ.path r-η.path c) by ring,
      show η.path d-γ.path r=-(γ.path r-η.path d) by ring,inv_neg,inv_neg]
    ring
  have hD : ∀ z ∈ γ.path '' Icc a b,
      HasDerivAt (fun z => Complex.log (rot*(z-η.path d))-Complex.log (rot*(z-η.path c))) (f z) z := by
    rintro _ ⟨r,hr,rfl⟩
    exact (hasDerivAt_log_rotated hrot (hSlit r hr d ⟨hcd,le_rfl⟩)).sub
      (hasDerivAt_log_rotated hrot (hSlit r hr c ⟨le_rfl,hcd⟩))
  have hC : ContinuousOn f (γ.path '' Icc a b) := by
    apply ((continuousOn_id.sub continuousOn_const).inv₀ ?_).sub
      ((continuousOn_id.sub continuousOn_const).inv₀ ?_)
    · rintro _ ⟨r,hr,rfl⟩
      exact sub_ne_zero.mpr (hNo r hr d ⟨hcd,le_rfl⟩).symm
    · rintro _ ⟨r,hr,rfl⟩
      exact sub_ne_zero.mpr (hNo r hr c ⟨le_rfl,hcd⟩).symm
  rw [hEq,γ.integral_eq_sub_of_primitive hab hD hC]
  ring

theorem DysonContourArc.re_plain_doublePole_integral_eq_native_log_corners
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hSlit : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,-(γ.path r-η.path s) ∈ Complex.slitPlane) :
    (γ.integral (fun z => η.integral (fun w => (z-w)⁻¹^2))).re=
      Real.log ‖γ.path b-η.path d‖-Real.log ‖γ.path b-η.path c‖-
        Real.log ‖γ.path a-η.path d‖+Real.log ‖γ.path a-η.path c‖ := by
  have h := γ.double_plain_doublePole_integral_eq_rotated_log_corners hab hcd η (-1) (by norm_num)
    (by simpa only [neg_one_mul] using hSlit)
  rw [h]
  simp only [Complex.sub_re,Complex.add_re,Complex.log_re,neg_one_mul,norm_neg]

theorem DysonContourArc.re_reflected_plain_doublePole_difference_eq_native_log_ratios
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hSlit : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,-(γ.path r-η.path s) ∈ Complex.slitPlane)
    (hSlitStar : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,-(γ.path r-conj (η.path s)) ∈ Complex.slitPlane) :
    (γ.integral (fun z => η.integral (fun w => (z-w)⁻¹^2))-
      γ.integral (fun z => η.conjugate.integral (fun w => (z-w)⁻¹^2))).re=
      curveLogDistanceRatio (γ.path b) (η.path d)-curveLogDistanceRatio (γ.path b) (η.path c)-
        curveLogDistanceRatio (γ.path a) (η.path d)+curveLogDistanceRatio (γ.path a) (η.path c) := by
  rw [Complex.sub_re,γ.re_plain_doublePole_integral_eq_native_log_corners hab hcd η hSlit,
    γ.re_plain_doublePole_integral_eq_native_log_corners hab hcd η.conjugate hSlitStar]
  dsimp only [curveLogDistanceRatio,DysonContourArc.conjugate]
  ring

end
end AggarwalHuang
