import AggarwalHuang.DysonGlobalRadialAscent
import AggarwalHuang.DysonContourReparametrization

/-!
# Exact affine changes of native contour parameters
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def affineIntervalParameter (a b c d r : ℝ) : ℝ := a+(b-a)*(r-c)/(d-c)

theorem hasDerivAt_affineIntervalParameter (a b c d r : ℝ) :
    HasDerivAt (affineIntervalParameter a b c d) ((b-a)/(d-c)) r := by
  unfold affineIntervalParameter
  simpa only [id_eq,mul_one] using
    (((((hasDerivAt_id r).sub_const c).const_mul (b-a)).div_const (d-c)).const_add a)

@[simp] theorem affineIntervalParameter_left (a b c d : ℝ) : affineIntervalParameter a b c d c=a := by
  simp only [affineIntervalParameter,sub_self,mul_zero,zero_div,add_zero]

@[simp] theorem affineIntervalParameter_right (a b c d : ℝ) (hcd : c ≠ d) :
    affineIntervalParameter a b c d d=b := by
  unfold affineIntervalParameter
  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm hcd))]
  ring

theorem affineIntervalParameter_mapsTo {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d) :
    MapsTo (affineIntervalParameter a b c d) (Icc c d) (Icc a b) := by
  intro r hr
  have hDen : 0 < d-c := sub_pos.mpr hcd
  have hLower : 0 ≤ (r-c)/(d-c) := div_nonneg (sub_nonneg.mpr hr.1) hDen.le
  have hUpper : (r-c)/(d-c) ≤ 1 := (div_le_one hDen).mpr (by linarith only [hr.2])
  have hProductLower := mul_nonneg (sub_nonneg.mpr hab) hLower
  have hProductUpper := mul_le_mul_of_nonneg_left hUpper (sub_nonneg.mpr hab)
  rw [show affineIntervalParameter a b c d r=a+(b-a)*((r-c)/(d-c)) by
    unfold affineIntervalParameter;ring]
  exact ⟨by linarith only [hProductLower],by linarith only [hProductUpper]⟩

def affineDysonContourArc (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d) : DysonContourArc c d :=
  (c1DysonContourArc S hDiff hDeriv a b).reparametrize hcd.le hDeriv.continuousOn
    (fun r _ => (hDiff r).hasDerivAt) (affineIntervalParameter a b c d) (fun _ => (b-a)/(d-c))
    (by unfold affineIntervalParameter;fun_prop) continuousOn_const
    (fun r _ => hasDerivAt_affineIntervalParameter a b c d r) (affineIntervalParameter_mapsTo hab hcd)

theorem hasDerivAt_affineDysonContourArc (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) {a b c d r : ℝ} (hab : a ≤ b) (hcd : c < d)
    (hr : r ∈ Icc c d) :
    HasDerivAt (affineDysonContourArc S hDiff hDeriv hab hcd).path
      ((affineDysonContourArc S hDiff hDeriv hab hcd).velocity r) r :=
  hasDerivAt_dysonContour_reparametrized_path (c1DysonContourArc S hDiff hDeriv a b)
    (fun q _ => (hDiff q).hasDerivAt) (affineIntervalParameter a b c d) (fun _ => (b-a)/(d-c))
    (fun q _ => hasDerivAt_affineIntervalParameter a b c d q) (affineIntervalParameter_mapsTo hab hcd) hr

theorem affineDysonContourArc_integral (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    {f : ℂ → ℂ} (hf : ContinuousOn f (S '' Icc a b)) :
    (affineDysonContourArc S hDiff hDeriv hab hcd).integral f=
      (c1DysonContourArc S hDiff hDeriv a b).integral f := by
  have h := DysonContourArc.integral_reparametrize (c1DysonContourArc S hDiff hDeriv a b) hcd.le
    hDeriv.continuousOn (fun r _ => (hDiff r).hasDerivAt) (affineIntervalParameter a b c d)
    (fun _ => (b-a)/(d-c)) (by unfold affineIntervalParameter;fun_prop) continuousOn_const
    (fun r _ => hasDerivAt_affineIntervalParameter a b c d r)
    (affineIntervalParameter_mapsTo hab hcd) hf
  simp only [affineIntervalParameter_left,affineIntervalParameter_right a b c d hcd.ne] at h
  exact h

end

end AggarwalHuang
