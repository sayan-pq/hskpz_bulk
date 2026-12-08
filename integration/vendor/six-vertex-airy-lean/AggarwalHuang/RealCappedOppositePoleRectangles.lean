import AggarwalHuang.NativePlainDoublePoleCorners
import AggarwalHuang.ExponentialDoublePoleConjugation

/-! # Finite real-capped opposite arms give exactly the two finite corner terms -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem curveLogDistanceRatio_eq_zero_of_real_first (w z : ℂ) (hw : w.im=0) :
    curveLogDistanceRatio w z=0 := by
  have hW : conj w=w := by apply Complex.ext <;> simp [hw]
  have hArg : w-conj z=conj (w-z) := by rw [map_sub,hW]
  simp only [curveLogDistanceRatio,hArg,Complex.norm_conj,sub_self]

theorem curveLogDistanceRatio_eq_zero_of_real_second (w z : ℂ) (hz : z.im=0) :
    curveLogDistanceRatio w z=0 := by
  have hZ : conj z=z := by apply Complex.ext <;> simp [hz]
  simp only [curveLogDistanceRatio,hZ,sub_self]

theorem curveExponentialPrimitiveReflectionDifference_re_eq_zero_of_real_first
    {δ : ℝ} (hδ : 0 < δ) (w z : ℂ) (hw : w.im=0) (hSlit : w-z ∈ Complex.slitPlane) :
    (curveExponentialPrimitiveReflectionDifference δ w z).re=0 := by
  have hW : conj w=w := by apply Complex.ext <;> simp [hw]
  have hArg : w-conj z=conj (w-z) := by rw [map_sub,hW]
  simp only [curveExponentialPrimitiveReflectionDifference,hArg,
    scaledExponentialDoublePolePrimitive_conj hδ hSlit,Complex.sub_re,Complex.conj_re,sub_self]

theorem curveExponentialPrimitiveReflectionDifference_eq_zero_of_real_second
    (δ : ℝ) (w z : ℂ) (hz : z.im=0) :
    curveExponentialPrimitiveReflectionDifference δ w z=0 := by
  have hZ : conj z=z := by apply Complex.ext <;> simp [hz]
  simp only [curveExponentialPrimitiveReflectionDifference,hZ,sub_self]

theorem DysonContourArc.re_reflected_plain_doublePole_real_caps_eq_finite_corner
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hRealγ : (γ.path a).im=0) (hRealη : (η.path d).im=0)
    (hSlit : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,-(γ.path r-η.path s) ∈ Complex.slitPlane)
    (hSlitStar : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,-(γ.path r-conj (η.path s)) ∈ Complex.slitPlane) :
    (γ.integral (fun z => η.integral (fun w => (z-w)⁻¹^2))-
      γ.integral (fun z => η.conjugate.integral (fun w => (z-w)⁻¹^2))).re=
      -curveLogDistanceRatio (γ.path b) (η.path c) := by
  rw [γ.re_reflected_plain_doublePole_difference_eq_native_log_ratios hab hcd η hSlit hSlitStar,
    curveLogDistanceRatio_eq_zero_of_real_second _ _ hRealη,
    curveLogDistanceRatio_eq_zero_of_real_first _ _ hRealγ,
    curveLogDistanceRatio_eq_zero_of_real_first _ _ hRealγ]
  ring

theorem DysonContourArc.re_reflected_exponential_doublePole_real_caps_eq_finite_corner
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d) {δ : ℝ} (hδ : 0 < δ)
    (hRealγ : (γ.path b).im=0) (hRealη : (η.path c).im=0)
    (hSlit : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r-η.path s ∈ Complex.slitPlane)
    (hSlitStar : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r-conj (η.path s) ∈ Complex.slitPlane) :
    (γ.integral (fun z => η.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))-
      γ.integral (fun z => η.conjugate.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))).re=
      (curveExponentialPrimitiveReflectionDifference δ (γ.path a) (η.path d)).re := by
  rw [γ.reflected_exponential_doublePole_difference_eq_corners hab hcd η hδ hSlit hSlitStar,
    curveExponentialPrimitiveReflectionDifference_eq_zero_of_real_second _ _ _ hRealη,
    curveExponentialPrimitiveReflectionDifference_eq_zero_of_real_second _ _ _ hRealη]
  simp only [Complex.add_re,Complex.sub_re,Complex.zero_re,
    curveExponentialPrimitiveReflectionDifference_re_eq_zero_of_real_first hδ _ _ hRealγ
      (hSlit b ⟨hab,le_rfl⟩ d ⟨hcd,le_rfl⟩)]
  ring

end
end AggarwalHuang
