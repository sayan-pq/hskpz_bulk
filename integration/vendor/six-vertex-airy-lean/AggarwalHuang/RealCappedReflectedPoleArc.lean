import AggarwalHuang.CurveWeightedExponentialPoleArmLimit
import AggarwalHuang.WeightedPlainStripIntegralLimit

/-! # Exact reflected weighted pole integrals at real cap endpoints -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem re_weighted_reflection_at_real_eq_zero
    (f : ℂ → ℂ) (w c z : ℂ) (hz : z.im=0)
    (hConj : f (conj (z-w))=conj (f (z-w))) :
    (c*f (z-w)-conj c*f (z-conj w)).re=0 := by
  have hZ : conj z=z := by apply Complex.ext <;> simp [hz]
  have hArg : z-conj w=conj (z-w) := by rw [map_sub,hZ]
  rw [hArg,hConj,←map_mul]
  simp only [Complex.sub_re,Complex.conj_re,sub_self]

theorem DysonContourArc.doublePole_integral_eq_inverse_endpoints
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b) (w : ℂ)
    (hNo : ∀ r ∈ Icc a b,γ.path r ≠ w) :
    γ.integral (fun z => (w-z)⁻¹^2)=(γ.path a-w)⁻¹-(γ.path b-w)⁻¹ := by
  have h := γ.integral_eq_sub_of_primitive hab (f:=fun z => (w-z)⁻¹^2) (F:=fun z => -(z-w)⁻¹)
  apply (show γ.integral (fun z => (w-z)⁻¹^2)=-(γ.path b-w)⁻¹-(-(γ.path a-w)⁻¹) from ?_).trans (by ring)
  apply h
  · rintro z ⟨r,hr,rfl⟩
    have hN := sub_ne_zero.mpr (hNo r hr)
    have hD := ((hasDerivAt_inv hN).comp (γ.path r)
      ((hasDerivAt_id (γ.path r)).sub_const w)).neg
    convert hD using 1
    · rfl
    · rw [show w-γ.path r=-(γ.path r-w) by ring,inv_neg,neg_sq,inv_pow]
      simp
  · have hPow : ContinuousOn (fun z : ℂ => ((z-w)^2)⁻¹) (γ.path '' Icc a b) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ (by
        rintro z ⟨r,hr,rfl⟩
        exact pow_ne_zero _ (sub_ne_zero.mpr (hNo r hr)))
    convert hPow using 1
    funext z
    rw [show w-z=-(z-w) by ring,inv_neg,neg_sq,inv_pow]

theorem DysonContourArc.re_weighted_reflected_plain_right_cap_eq
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b) (w c : ℂ)
    (hReal : (γ.path b).im=0)
    (hNo : ∀ r ∈ Icc a b,γ.path r ≠ w)
    (hNoStar : ∀ r ∈ Icc a b,γ.path r ≠ conj w) :
    (c*γ.integral (fun z => (w-z)⁻¹^2)-
      conj c*γ.integral (fun z => (conj w-z)⁻¹^2)).re=
      (c*(γ.path a-w)⁻¹-conj c*(γ.path a-conj w)⁻¹).re := by
  have hRemote := re_weighted_reflection_at_real_eq_zero (fun z : ℂ => z⁻¹) w c (γ.path b) hReal
    (by simp only [map_inv₀])
  rw [γ.doublePole_integral_eq_inverse_endpoints hab w hNo,
    γ.doublePole_integral_eq_inverse_endpoints hab (conj w) hNoStar]
  simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im] at hRemote ⊢
  linarith only [hRemote]

theorem DysonContourArc.re_weighted_reflected_plain_left_cap_eq
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b) (w c : ℂ)
    (hReal : (γ.path a).im=0)
    (hNo : ∀ r ∈ Icc a b,γ.path r ≠ w)
    (hNoStar : ∀ r ∈ Icc a b,γ.path r ≠ conj w) :
    (c*γ.integral (fun z => (w-z)⁻¹^2)-
      conj c*γ.integral (fun z => (conj w-z)⁻¹^2)).re=
      (c*(w-γ.path b)⁻¹-conj c*(conj w-γ.path b)⁻¹).re := by
  have hRemote := re_weighted_reflection_at_real_eq_zero (fun z : ℂ => z⁻¹) w c (γ.path a) hReal
    (by simp only [map_inv₀])
  have hInv (z v : ℂ) : (v-z)⁻¹=-(z-v)⁻¹ := by rw [show v-z=-(z-v) by ring,inv_neg]
  rw [γ.doublePole_integral_eq_inverse_endpoints hab w hNo,
    γ.doublePole_integral_eq_inverse_endpoints hab (conj w) hNoStar,
    hInv (γ.path b) w,hInv (γ.path b) (conj w)]
  simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.neg_re,Complex.neg_im] at hRemote ⊢
  linarith only [hRemote]

theorem DysonContourArc.re_weighted_reflected_exponential_right_cap_eq
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b)
    {δ : ℝ} (hδ : 0 < δ) (w c : ℂ) (hReal : (γ.path b).im=0)
    (hSlit : ∀ r ∈ Icc a b,γ.path r-w ∈ Complex.slitPlane)
    (hSlitStar : ∀ r ∈ Icc a b,γ.path r-conj w ∈ Complex.slitPlane) :
    (c*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2)-
      conj c*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(z-conj w))/(z-conj w)^2)).re=
      -(c*scaledExponentialDoublePolePrimitiveDeriv δ (γ.path a-w)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (γ.path a-conj w)).re := by
  have hRemote := re_weighted_reflection_at_real_eq_zero
    (scaledExponentialDoublePolePrimitiveDeriv δ) w c (γ.path b) hReal
    (scaledExponentialDoublePolePrimitiveDeriv_conj hδ (hSlit b ⟨hab,le_rfl⟩))
  rw [γ.exponential_right_doublePole_integral_eq_deriv_endpoints hab hδ w hSlit,
    γ.exponential_right_doublePole_integral_eq_deriv_endpoints hab hδ (conj w) hSlitStar]
  simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im] at hRemote ⊢
  linarith only [hRemote]

theorem DysonContourArc.re_weighted_reflected_exponential_left_cap_eq
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b)
    {δ : ℝ} (hδ : 0 < δ) (w c : ℂ) (hReal : (γ.path a).im=0)
    (hSlit : ∀ r ∈ Icc a b,w-γ.path r ∈ Complex.slitPlane)
    (hSlitStar : ∀ r ∈ Icc a b,conj w-γ.path r ∈ Complex.slitPlane) :
    (c*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2)-
      conj c*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(conj w-z))/(conj w-z)^2)).re=
      -(c*scaledExponentialDoublePolePrimitiveDeriv δ (w-γ.path b)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (conj w-γ.path b)).re := by
  have hZ : conj (γ.path a)=γ.path a := by apply Complex.ext <;> simp [hReal]
  have hConj : scaledExponentialDoublePolePrimitiveDeriv δ (conj w-γ.path a)=
      conj (scaledExponentialDoublePolePrimitiveDeriv δ (w-γ.path a)) := by
    have h := scaledExponentialDoublePolePrimitiveDeriv_conj hδ (hSlit a ⟨le_rfl,hab⟩)
    simpa only [map_sub,hZ] using h
  have hRemote : (c*scaledExponentialDoublePolePrimitiveDeriv δ (w-γ.path a)-
      conj c*scaledExponentialDoublePolePrimitiveDeriv δ (conj w-γ.path a)).re=0 := by
    rw [hConj,←map_mul]
    simp only [Complex.sub_re,Complex.conj_re,sub_self]
  rw [γ.exponential_doublePole_integral_eq_deriv_endpoints hab hδ w hSlit,
    γ.exponential_doublePole_integral_eq_deriv_endpoints hab hδ (conj w) hSlitStar]
  simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im] at hRemote ⊢
  linarith only [hRemote]

end
end AggarwalHuang
