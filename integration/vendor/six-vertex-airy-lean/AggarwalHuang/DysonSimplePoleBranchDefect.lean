import AggarwalHuang.DysonExponentialBranchDefect

/-! # The exact branch correction is a one-pole native defect independent of the graph variable -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000

def nativeReflectedSimplePoleLogDefect {a b : ℝ} (U : DysonContourArc a b) (v : ℂ) : ℂ :=
  (U.integral (fun z => (z-v)⁻¹)-U.conjugate.integral (fun z => (z-v)⁻¹))-
    ((Complex.log (v-U.path b)-Complex.log (v-conj (U.path b)))-
      (Complex.log (v-U.path a)-Complex.log (v-conj (U.path a))))

theorem DysonContourArc.rational_twoPole_integral_eq_simplePole_difference
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {w v : ℂ} (hwv : w ≠ v)
    (hw : w ∉ U.path '' Icc a b) (hv : v ∉ U.path '' Icc a b) :
    U.integral (fun z => 1/((z-w)*(z-v)))=
      (U.integral (fun z => (z-w)⁻¹)-U.integral (fun z => (z-v)⁻¹))/(w-v) := by
  have hW : ContinuousOn (fun z : ℂ => (z-w)⁻¹) (U.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr fun he => hw (he ▸ hz))
  have hV : ContinuousOn (fun z : ℂ => (z-v)⁻¹) (U.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr fun he => hv (he ▸ hz))
  unfold DysonContourArc.integral
  rw [←intervalIntegral.integral_sub (U.intervalIntegrable_integrand hab hW) (U.intervalIntegrable_integrand hab hV),
    ←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro r hr
  have hrr : r ∈ Icc a b := by simpa only [uIcc_of_le hab] using hr
  have hzw : U.path r-w ≠ 0 := sub_ne_zero.mpr fun he => hw ⟨r,hrr,he⟩
  have hzv : U.path r-v ≠ 0 := sub_ne_zero.mpr fun he => hv ⟨r,hrr,he⟩
  field_simp [sub_ne_zero.mpr hwv,hzw,hzv]
  ring

theorem DysonContourArc.rational_branch_defect_eq_simplePole_defect
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {w v : ℂ} (hwv : w ≠ v)
    (hW : ∀ r ∈ Icc a b,w-U.path r ∈ Complex.slitPlane)
    (hWStar : ∀ r ∈ Icc a b,w-conj (U.path r) ∈ Complex.slitPlane)
    (hV : v ∉ U.path '' Icc a b) (hVStar : v ∉ U.conjugate.path '' Icc a b) :
    (U.integral (fun z => 1/((z-w)*(z-v)))-
      U.conjugate.integral (fun z => 1/((z-w)*(z-v))))-
      (rationalArmLogCut w v (U.path b)-rationalArmLogCut w v (U.path a))/(w-v)=
      -nativeReflectedSimplePoleLogDefect U v/(w-v) := by
  have hw : w ∉ U.path '' Icc a b := by
    rintro ⟨r,hr,he⟩
    exact Complex.slitPlane_ne_zero (hW r hr) (by rw [he];ring)
  have hwStar : w ∉ U.conjugate.path '' Icc a b := by
    rintro ⟨r,hr,he⟩
    exact Complex.slitPlane_ne_zero (hWStar r hr) (by change conj (U.path r)=w at he;rw [he];ring)
  have hIw := U.integral_simplePole_of_slit hab w (-1) (by norm_num) (fun r hr => by
    simpa only [neg_one_mul,neg_sub] using hW r hr)
  have hIwStar := U.conjugate.integral_simplePole_of_slit hab w (-1) (by norm_num) (fun r hr => by
    rw [neg_one_mul, neg_sub]
    exact hWStar r hr)
  simp only [neg_one_mul,neg_sub] at hIw hIwStar
  rw [U.rational_twoPole_integral_eq_simplePole_difference hab hwv hw hV,
    U.conjugate.rational_twoPole_integral_eq_simplePole_difference hab hwv hwStar hVStar,hIw,hIwStar]
  unfold nativeReflectedSimplePoleLogDefect rationalArmLogCut
  change _= -((U.integral _-U.conjugate.integral _)-
    ((Complex.log (v-U.path b)-Complex.log (v-conj (U.path b)))-
    (Complex.log (v-U.path a)-Complex.log (v-conj (U.path a)))))/(w-v)
  change ((Complex.log (w-U.path b)-Complex.log (w-U.path a)-U.integral _)/(w-v)-
    (Complex.log (w-conj (U.path b))-Complex.log (w-conj (U.path a))-U.conjugate.integral _)/(w-v))-_=_
  ring

theorem DysonContourArc.exponential_branch_defect_eq_simplePole_defect
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (U : DysonContourArc a b)
    {w v : ℂ} (hwv : w ≠ v)
    (hW : ∀ r ∈ Icc a b,w-U.path r ∈ Complex.slitPlane)
    (hWStar : ∀ r ∈ Icc a b,w-conj (U.path r) ∈ Complex.slitPlane)
    (hV : v ∉ U.path '' Icc a b) (hVStar : v ∉ U.conjugate.path '' Icc a b) :
    (U.integral (fun z => Complex.exp ((δ:ℂ)*z)/((z-w)*(z-v)))-
      U.conjugate.integral (fun z => Complex.exp ((δ:ℂ)*z)/((z-w)*(z-v))))-
      (exponentialArmLogCut δ w v (U.path b)-exponentialArmLogCut δ w v (U.path a))/(w-v)=
      -Complex.exp ((δ:ℂ)*v)*nativeReflectedSimplePoleLogDefect U v/(w-v) := by
  rw [U.exponential_branch_defect_eq_weighted_rational_defect hab hδ hwv hW hWStar hV hVStar,
    U.rational_branch_defect_eq_simplePole_defect hab hwv hW hWStar hV hVStar]
  ring

end
end AggarwalHuang
