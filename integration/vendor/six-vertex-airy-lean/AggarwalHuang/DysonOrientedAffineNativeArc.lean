import AggarwalHuang.DysonAffineNativeArc

/-!
# Affine native arcs with either source orientation
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem affineIntervalParameter_mapsTo_uIcc {a b c d : ℝ} (hcd : c < d) :
    MapsTo (affineIntervalParameter a b c d) (Icc c d) (uIcc a b) := by
  by_cases hab : a ≤ b
  · simpa only [uIcc_of_le hab] using affineIntervalParameter_mapsTo hab hcd
  · have hba : b ≤ a := le_of_not_ge hab
    intro r hr
    have hDen : 0 < d-c := sub_pos.mpr hcd
    have hLower : 0 ≤ (r-c)/(d-c) := div_nonneg (sub_nonneg.mpr hr.1) hDen.le
    have hUpper : (r-c)/(d-c) ≤ 1 := (div_le_one hDen).mpr (by linarith only [hr.2])
    have hProductUpper := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba) hLower
    have hProductLower := mul_le_mul_of_nonpos_left hUpper (sub_nonpos.mpr hba)
    rw [uIcc_of_ge hba,show affineIntervalParameter a b c d r=a+(b-a)*((r-c)/(d-c)) by
      unfold affineIntervalParameter;ring]
    exact ⟨by linarith only [hProductLower],by linarith only [hProductUpper]⟩

def orientedAffineDysonContourArc (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (a b c d : ℝ) (hcd : c < d) : DysonContourArc c d :=
  (c1DysonContourArc S hDiff hDeriv (min a b) (max a b)).reparametrize hcd.le hDeriv.continuousOn
    (fun r _ => (hDiff r).hasDerivAt) (affineIntervalParameter a b c d) (fun _ => (b-a)/(d-c))
    (by unfold affineIntervalParameter;fun_prop) continuousOn_const
    (fun r _ => hasDerivAt_affineIntervalParameter a b c d r) (affineIntervalParameter_mapsTo_uIcc hcd)

@[simp] theorem orientedAffineDysonContourArc_path (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (a b c d : ℝ) (hcd : c < d) (r : ℝ) :
    (orientedAffineDysonContourArc S hDiff hDeriv a b c d hcd).path r=
      S (affineIntervalParameter a b c d r) := rfl

theorem hasDerivAt_orientedAffineDysonContourArc (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (a b c d : ℝ) (hcd : c < d) {r : ℝ} (hr : r ∈ Icc c d) :
    HasDerivAt (orientedAffineDysonContourArc S hDiff hDeriv a b c d hcd).path
      ((orientedAffineDysonContourArc S hDiff hDeriv a b c d hcd).velocity r) r :=
  hasDerivAt_dysonContour_reparametrized_path (c1DysonContourArc S hDiff hDeriv (min a b) (max a b))
    (fun q _ => (hDiff q).hasDerivAt) (affineIntervalParameter a b c d) (fun _ => (b-a)/(d-c))
    (fun q _ => hasDerivAt_affineIntervalParameter a b c d q) (affineIntervalParameter_mapsTo_uIcc hcd) hr

theorem orientedAffineDysonContourArc_integral (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (a b c d : ℝ) (hcd : c < d)
    {f : ℂ → ℂ} (hf : ContinuousOn f (S '' uIcc a b)) :
    (orientedAffineDysonContourArc S hDiff hDeriv a b c d hcd).integral f=
      (c1DysonContourArc S hDiff hDeriv a b).integral f := by
  have h := DysonContourArc.integral_reparametrize (c1DysonContourArc S hDiff hDeriv (min a b) (max a b)) hcd.le
    hDeriv.continuousOn (fun r _ => (hDiff r).hasDerivAt) (affineIntervalParameter a b c d)
    (fun _ => (b-a)/(d-c)) (by unfold affineIntervalParameter;fun_prop) continuousOn_const
    (fun r _ => hasDerivAt_affineIntervalParameter a b c d r)
    (affineIntervalParameter_mapsTo_uIcc hcd) hf
  simp only [affineIntervalParameter_left,affineIntervalParameter_right a b c d hcd.ne] at h
  exact h

end

end AggarwalHuang
