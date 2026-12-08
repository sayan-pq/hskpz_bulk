import AggarwalHuang.LogNormCurveIntegrationByParts
import AggarwalHuang.DysonContourArcs
import AggarwalHuang.DysonTiltedEnclosingContour
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite real double-pole integrals are logarithmic corner terms

These identities retain the signed real integral. They do not assert
absolute convergence on infinite opposite arms, and they require no
branch of the complex logarithm.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem re_integral_curve_simplePole_eq_log_norm {a b : ℝ} (hab : a ≤ b)
    (Z V : ℝ → ℂ) (hZ : ContinuousOn Z (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hD : ∀ r ∈ Ioo a b, HasDerivAt Z (V r) r)
    (w : ℂ) (hNo : ∀ r ∈ Icc a b, Z r ≠ w) :
    (∫ r in a..b, V r/(Z r-w)).re = Real.log ‖Z b-w‖-Real.log ‖Z a-w‖ := by
  have hQ : ContinuousOn (fun r => V r/(Z r-w)) (Icc a b) :=
    hV.div (hZ.sub continuousOn_const) (fun r hr => sub_ne_zero.mpr (hNo r hr))
  have hL : ContinuousOn (fun r => Real.log ‖Z r-w‖) (Icc a b) :=
    (hZ.sub continuousOn_const).norm.log (fun r hr => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hNo r hr)))
  have hLD (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun q => Real.log ‖Z q-w‖) (V r/(Z r-w)).re r := by
    have h := hasDerivAt_log_norm_sub_curve (hD r hr) (hNo r ⟨hr.1.le,hr.2.le⟩).symm
    convert h using 1
    · funext q
      rw [norm_sub_rev]
    · rw [show w-Z r = -(Z r-w) by ring,div_neg,Complex.neg_re,neg_neg]
  have hRe : (∫ r in a..b, V r/(Z r-w)).re = ∫ r in a..b, (V r/(Z r-w)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hQ.intervalIntegrable_of_Icc hab)).symm
  exact hRe.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hL hLD
    ((Complex.continuous_re.comp_continuousOn hQ).intervalIntegrable_of_Icc hab))

theorem integral_curve_doublePole_eq_inverse_endpoints {a b : ℝ} (hab : a ≤ b)
    (Z V : ℝ → ℂ) (hZ : ContinuousOn Z (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hD : ∀ r ∈ Ioo a b, HasDerivAt Z (V r) r)
    (w : ℂ) (hNo : ∀ r ∈ Icc a b, w ≠ Z r) :
    (∫ r in a..b, V r/(w-Z r)^2) = (w-Z b)⁻¹-(w-Z a)⁻¹ := by
  have hP : ContinuousOn (fun r => (w-Z r)⁻¹) (Icc a b) :=
    (continuousOn_const.sub hZ).inv₀ (fun r hr => sub_ne_zero.mpr (hNo r hr))
  have hQ : ContinuousOn (fun r => V r/(w-Z r)^2) (Icc a b) :=
    hV.div ((continuousOn_const.sub hZ).pow 2)
      (fun r hr => pow_ne_zero _ (sub_ne_zero.mpr (hNo r hr)))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hP ?_
    (hQ.intervalIntegrable_of_Icc hab)
  intro r hr
  have hInv := (hasDerivAt_inv (sub_ne_zero.mpr (hNo r ⟨hr.1.le,hr.2.le⟩))).scomp r
    ((hD r hr).const_sub w)
  convert hInv using 1
  · rfl
  simp only [smul_eq_mul,neg_mul,mul_neg,neg_neg,div_eq_mul_inv]

theorem re_double_curve_doublePole_integral_eq_log_corners
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (X VX Z VZ : ℝ → ℂ)
    (hX : ContinuousOn X (Icc a b)) (hVX : ContinuousOn VX (Icc a b))
    (hDX : ∀ r ∈ Ioo a b, HasDerivAt X (VX r) r)
    (hZ : ContinuousOn Z (Icc c d)) (hVZ : ContinuousOn VZ (Icc c d))
    (hDZ : ∀ s ∈ Ioo c d, HasDerivAt Z (VZ s) s)
    (hNo : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d, X r ≠ Z s) :
    (∫ r in a..b, VX r*(∫ s in c..d, VZ s/(X r-Z s)^2)).re =
      Real.log ‖X b-Z d‖-Real.log ‖X a-Z d‖-
        Real.log ‖X b-Z c‖+Real.log ‖X a-Z c‖ := by
  have hNoD (r : ℝ) (hr : r ∈ Icc a b) : X r ≠ Z d := hNo r hr d ⟨hcd,le_rfl⟩
  have hNoC (r : ℝ) (hr : r ∈ Icc a b) : X r ≠ Z c := hNo r hr c ⟨le_rfl,hcd⟩
  have hID : IntervalIntegrable (fun r => VX r/(X r-Z d)) volume a b :=
    (hVX.div (hX.sub continuousOn_const) (fun r hr => sub_ne_zero.mpr (hNoD r hr))).intervalIntegrable_of_Icc hab
  have hIC : IntervalIntegrable (fun r => VX r/(X r-Z c)) volume a b :=
    (hVX.div (hX.sub continuousOn_const) (fun r hr => sub_ne_zero.mpr (hNoC r hr))).intervalIntegrable_of_Icc hab
  have hInner : (∫ r in a..b, VX r*(∫ s in c..d, VZ s/(X r-Z s)^2)) =
      ∫ r in a..b, VX r*((X r-Z d)⁻¹-(X r-Z c)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hab] at hr
    change VX r*(∫ s in c..d, VZ s/(X r-Z s)^2) = VX r*((X r-Z d)⁻¹-(X r-Z c)⁻¹)
    rw [integral_curve_doublePole_eq_inverse_endpoints hcd Z VZ hZ hVZ hDZ (X r) (hNo r hr)]
  rw [hInner]
  simp_rw [mul_sub,←div_eq_mul_inv]
  rw [intervalIntegral.integral_sub hID hIC,Complex.sub_re,
    re_integral_curve_simplePole_eq_log_norm hab X VX hX hVX hDX (Z d) hNoD,
    re_integral_curve_simplePole_eq_log_norm hab X VX hX hVX hDX (Z c) hNoC]
  ring

theorem DysonContourArc.re_doublePole_integral_eq_log_corners
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    (hVγ : ContinuousOn γ.velocity (Icc a b)) (hVδ : ContinuousOn δ.velocity (Icc c d))
    (hDγ : ∀ r ∈ Ioo a b, HasDerivAt γ.path (γ.velocity r) r)
    (hDδ : ∀ s ∈ Ioo c d, HasDerivAt δ.path (δ.velocity s) s)
    (hNo : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d, γ.path r ≠ δ.path s) :
    (γ.integral (fun z => δ.integral (fun w => (z-w)⁻¹^2))).re =
      Real.log ‖γ.path b-δ.path d‖-Real.log ‖γ.path a-δ.path d‖-
        Real.log ‖γ.path b-δ.path c‖+Real.log ‖γ.path a-δ.path c‖ := by
  have h := re_double_curve_doublePole_integral_eq_log_corners hab hcd
    γ.path γ.velocity δ.path δ.velocity γ.continuousOn_path hVγ hDγ δ.continuousOn_path hVδ hDδ hNo
  convert h using 1
  unfold DysonContourArc.integral
  apply congrArg Complex.re
  apply intervalIntegral.integral_congr
  intro r _
  change γ.velocity r*(∫ s in c..d,δ.velocity s*(γ.path r-δ.path s)⁻¹^2) =
    γ.velocity r*(∫ s in c..d,δ.velocity s/(γ.path r-δ.path s)^2)
  apply congrArg (fun z : ℂ => γ.velocity r*z)
  apply intervalIntegral.integral_congr
  intro s _
  change δ.velocity s*(γ.path r-δ.path s)⁻¹^2 = δ.velocity s/(γ.path r-δ.path s)^2
  rw [div_eq_mul_inv,inv_pow]

def curveLogDistanceRatio (w z : ℂ) : ℝ :=
  Real.log ‖w-z‖-Real.log ‖w-conj z‖

theorem DysonContourArc.re_reflected_doublePole_difference_eq_log_ratios
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    (hVγ : ContinuousOn γ.velocity (Icc a b)) (hVδ : ContinuousOn δ.velocity (Icc c d))
    (hDγ : ∀ r ∈ Ioo a b, HasDerivAt γ.path (γ.velocity r) r)
    (hDδ : ∀ s ∈ Ioo c d, HasDerivAt δ.path (δ.velocity s) s)
    (hNo : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d, γ.path r ≠ δ.path s)
    (hNoStar : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d, γ.path r ≠ conj (δ.path s)) :
    (γ.integral (fun z => δ.integral (fun w => (z-w)⁻¹^2))-
      γ.integral (fun z => δ.conjugate.integral (fun w => (z-w)⁻¹^2))).re =
      curveLogDistanceRatio (γ.path b) (δ.path d)-curveLogDistanceRatio (γ.path a) (δ.path d)-
        curveLogDistanceRatio (γ.path b) (δ.path c)+curveLogDistanceRatio (γ.path a) (δ.path c) := by
  have hDStar (s : ℝ) (hs : s ∈ Ioo c d) :
      HasDerivAt δ.conjugate.path (δ.conjugate.velocity s) s :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hDδ s hs)
  have hVStar : ContinuousOn δ.conjugate.velocity (Icc c d) :=
    Complex.continuous_conj.comp_continuousOn hVδ
  have hUU := γ.re_doublePole_integral_eq_log_corners hab hcd δ hVγ hVδ hDγ hDδ hNo
  have hUL := γ.re_doublePole_integral_eq_log_corners hab hcd δ.conjugate hVγ hVStar hDγ hDStar hNoStar
  rw [Complex.sub_re,hUU,hUL]
  dsimp only [curveLogDistanceRatio,DysonContourArc.conjugate]
  ring

end
end AggarwalHuang
