import AggarwalHuang.DysonArcTwoPolePrimitive
import AggarwalHuang.CurveRationalTwoPoleArm

/-! # Exact cancellation of two-pole branch defects before taking real parts

Subtracting the numerator's value at the second pole removes that pole.
The resulting primitive requires a logarithm domain only at the first pole.
In particular the second pole may lie on either side of the arc.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

def regularizedTwoPolePrimitive (f : ℂ → ℂ) (w v z : ℂ) : ℂ :=
  twoPointDslopePrimitive f v w z+dslope f v w*Complex.log (w-z)

theorem hasDerivAt_regularizedTwoPolePrimitive {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {w v z : ℂ} (hw : w-z ∈ Complex.slitPlane) :
    HasDerivAt (regularizedTwoPolePrimitive f w v)
      (dslope f v z/(z-w)) z := by
  have hL := ((Complex.hasDerivAt_log hw).comp z ((hasDerivAt_id z).const_sub w)).const_mul
    (dslope f v w)
  have h := (hasDerivAt_twoPointDslopePrimitive hf v w z).add hL
  convert h using 1
  · rfl
  · have hzw : z ≠ w := fun he => Complex.slitPlane_ne_zero hw (by rw [he];ring)
    rw [dslope_of_ne _ hzw,slope_def_field]
    field_simp [sub_ne_zero.mpr hzw,sub_ne_zero.mpr (Ne.symm hzw)]
    ring

theorem DysonContourArc.integral_twoPole_sub_value_eq_regularized_endpoints
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w v : ℂ}
    (hW : ∀ r ∈ Icc a b,w-U.path r ∈ Complex.slitPlane)
    (hV : v ∉ U.path '' Icc a b) :
    U.integral (fun z => f z/((z-w)*(z-v)))-
      f v*U.integral (fun z => 1/((z-w)*(z-v)))=
        regularizedTwoPolePrimitive f w v (U.path b)-
          regularizedTwoPolePrimitive f w v (U.path a) := by
  let K : ℂ → ℂ := fun z => dslope f v z/(z-w)
  have hNW (z : ℂ) (hz : z ∈ U.path '' Icc a b) : z-w ≠ 0 := by
    obtain ⟨r,hr,rfl⟩ := hz
    exact sub_ne_zero.mpr fun he => Complex.slitPlane_ne_zero (hW r hr) (by rw [he];ring)
  have hNV (z : ℂ) (hz : z ∈ U.path '' Icc a b) : z-v ≠ 0 :=
    sub_ne_zero.mpr fun he => hV (he ▸ hz)
  have hDen : ContinuousOn (fun z : ℂ => ((z-w)*(z-v))⁻¹) (U.path '' Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).mul (continuousOn_id.sub continuousOn_const)).inv₀
      (fun z hz => mul_ne_zero (hNW z hz) (hNV z hz))
  have hIF : IntervalIntegrable (fun r => U.velocity r*(f (U.path r)/
      ((U.path r-w)*(U.path r-v)))) volume a b := by
    simpa only [div_eq_mul_inv,Pi.mul_def] using U.intervalIntegrable_integrand hab (hf.continuous.continuousOn.mul hDen)
  have hI1 : IntervalIntegrable (fun r => U.velocity r*(1/
      ((U.path r-w)*(U.path r-v)))) volume a b := by
    simpa only [one_div] using U.intervalIntegrable_integrand hab hDen
  have hEq : U.integral (fun z => f z/((z-w)*(z-v)))-
      f v*U.integral (fun z => 1/((z-w)*(z-v)))=U.integral K := by
    unfold DysonContourArc.integral
    rw [←intervalIntegral.integral_const_mul]
    rw [←intervalIntegral.integral_sub hIF (hI1.const_mul (f v))]
    apply intervalIntegral.integral_congr
    intro r hr
    have hrr : r ∈ Icc a b := by simpa only [uIcc_of_le hab] using hr
    have hzv : U.path r ≠ v := fun he => hV (he ▸ mem_image_of_mem _ hrr)
    dsimp only [K]
    rw [dslope_of_ne f hzv,slope_def_field]
    field_simp [hNW _ (mem_image_of_mem _ hrr),sub_ne_zero.mpr hzv]
  rw [hEq]
  apply U.integral_eq_sub_of_primitive hab
  · rintro z ⟨r,hr,rfl⟩
    exact hasDerivAt_regularizedTwoPolePrimitive hf (hW r hr)
  · exact (differentiable_dslope_entire hf v).continuous.continuousOn.div
      (continuousOn_id.sub continuousOn_const) hNW

theorem DysonContourArc.reflected_twoPole_branch_cancellation
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w v : ℂ}
    (hW : ∀ r ∈ Icc a b,w-U.path r ∈ Complex.slitPlane)
    (hWStar : ∀ r ∈ Icc a b,w-conj (U.path r) ∈ Complex.slitPlane)
    (hV : v ∉ U.path '' Icc a b) (hVStar : v ∉ U.conjugate.path '' Icc a b) :
    (U.integral (fun z => f z/((z-w)*(z-v)))-
      U.conjugate.integral (fun z => f z/((z-w)*(z-v))))-
      f v*(U.integral (fun z => 1/((z-w)*(z-v)))-
        U.conjugate.integral (fun z => 1/((z-w)*(z-v))))=
      (regularizedTwoPolePrimitive f w v (U.path b)-
        regularizedTwoPolePrimitive f w v (conj (U.path b)))-
      (regularizedTwoPolePrimitive f w v (U.path a)-
        regularizedTwoPolePrimitive f w v (conj (U.path a))) := by
  have h := U.integral_twoPole_sub_value_eq_regularized_endpoints hab hf hW hV
  have hStar := U.conjugate.integral_twoPole_sub_value_eq_regularized_endpoints hab hf hWStar hVStar
  change _= (regularizedTwoPolePrimitive f w v (U.path b)-
    regularizedTwoPolePrimitive f w v (U.conjugate.path b))-
    (regularizedTwoPolePrimitive f w v (U.path a)-
    regularizedTwoPolePrimitive f w v (U.conjugate.path a))
  linear_combination h-hStar

end
end AggarwalHuang
