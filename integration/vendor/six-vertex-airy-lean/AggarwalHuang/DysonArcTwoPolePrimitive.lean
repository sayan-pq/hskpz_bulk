import AggarwalHuang.VerticalContourDoublePole
import AggarwalHuang.DysonContourArcs
import Mathlib.Analysis.Complex.HasPrimitives

/-! # A branch-free native two-pole identity with explicit simple-pole terms -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 1200000

def twoPointDslopePrimitive (f : ℂ → ℂ) (w v z : ℂ) : ℂ :=
  Complex.wedgeIntegral 0 z (dslope (dslope f w) v)

theorem twoPoint_dslope_decomposition (f : ℂ → ℂ) {w v z : ℂ}
    (h₁₂ : w ≠ v) (hzw : z ≠ w) (hzv : z ≠ v) :
    f z/((z-w)*(z-v))=dslope (dslope f w) v z+
      (f w/(w-v))*(z-w)⁻¹+(f v/(v-w))*(z-v)⁻¹ := by
  rw [dslope_of_ne _ hzv,slope_def_field,dslope_of_ne f hzw,
    dslope_of_ne f (Ne.symm h₁₂),slope_def_field,slope_def_field]
  field_simp [sub_ne_zero.mpr h₁₂,sub_ne_zero.mpr (Ne.symm h₁₂),sub_ne_zero.mpr hzw,sub_ne_zero.mpr hzv]
  ring

theorem hasDerivAt_twoPointDslopePrimitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w v z : ℂ) :
    HasDerivAt (twoPointDslopePrimitive f w v) (dslope (dslope f w) v z) z := by
  have hD : Differentiable ℂ (dslope (dslope f w) v) :=
    differentiable_dslope_entire (differentiable_dslope_entire hf w) v
  have hOn : DifferentiableOn ℂ (dslope (dslope f w) v) (ball 0 (‖z‖+1)) := hD.differentiableOn
  exact hOn.isConservativeOn.hasDerivAt_wedgeIntegral hOn.continuousOn
    (by simp only [mem_ball,dist_zero_right];linarith : z ∈ ball 0 (‖z‖+1))

theorem DysonContourArc.integral_twoPole_eq_primitive_and_simplePoles {a b : ℝ} (hab : a ≤ b)
    (γ : DysonContourArc a b) {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w v : ℂ}
    (h₁₂ : w ≠ v) (hw : w ∉ γ.path '' Icc a b) (hv : v ∉ γ.path '' Icc a b) :
    γ.integral (fun z => f z/((z-w)*(z-v)))=
      twoPointDslopePrimitive f w v (γ.path b)-twoPointDslopePrimitive f w v (γ.path a)+
        (f w/(w-v))*γ.integral (fun z => (z-w)⁻¹)+
        (f v/(v-w))*γ.integral (fun z => (z-v)⁻¹) := by
  let H := dslope (dslope f w) v
  have hHD : Differentiable ℂ H := differentiable_dslope_entire (differentiable_dslope_entire hf w) v
  have hPw : ContinuousOn (fun z : ℂ => (z-w)⁻¹) (γ.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr fun he => hw (he ▸ hz))
  have hPv : ContinuousOn (fun z : ℂ => (z-v)⁻¹) (γ.path '' Icc a b) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr fun he => hv (he ▸ hz))
  have hIH := γ.intervalIntegrable_integrand hab hHD.continuous.continuousOn
  have hIw := γ.intervalIntegrable_integrand hab hPw
  have hIv := γ.intervalIntegrable_integrand hab hPv
  have hEq : γ.integral (fun z => f z/((z-w)*(z-v)))=
      γ.integral H+(f w/(w-v))*γ.integral (fun z => (z-w)⁻¹)+
        (f v/(v-w))*γ.integral (fun z => (z-v)⁻¹) := by
    unfold DysonContourArc.integral
    have hPoint (u : ℝ) (hu : u ∈ Icc a b) :
        γ.velocity u*(f (γ.path u)/((γ.path u-w)*(γ.path u-v)))=
          γ.velocity u*H (γ.path u)+(f w/(w-v))*(γ.velocity u*(γ.path u-w)⁻¹)+
          (f v/(v-w))*(γ.velocity u*(γ.path u-v)⁻¹) := by
      rw [twoPoint_dslope_decomposition f h₁₂
        (fun he => hw (he ▸ mem_image_of_mem _ hu)) (fun he => hv (he ▸ mem_image_of_mem _ hu))]
      dsimp only [H]
      ring
    have hEqInt : (∫ u in a..b,γ.velocity u*(f (γ.path u)/((γ.path u-w)*(γ.path u-v))))=
        ∫ u in a..b,γ.velocity u*H (γ.path u)+(f w/(w-v))*(γ.velocity u*(γ.path u-w)⁻¹)+
          (f v/(v-w))*(γ.velocity u*(γ.path u-v)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact hPoint u (by simpa only [uIcc_of_le hab] using hu)
    rw [hEqInt,intervalIntegral.integral_add (hIH.add (hIw.const_mul _)) (hIv.const_mul _),
      intervalIntegral.integral_add hIH (hIw.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hEq,γ.integral_eq_sub_of_primitive hab (fun z _ => hasDerivAt_twoPointDslopePrimitive hf w v z)
    hHD.continuous.continuousOn]

end
end AggarwalHuang
