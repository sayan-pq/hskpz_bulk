import AggarwalHuang.DysonSignedRadialCurve
import AggarwalHuang.DysonMorseComplementCurveRegularity
import AggarwalHuang.DysonMorseContourArcs

/-!
# Genuine derivatives of the signed radial ascent parameterization
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

set_option maxHeartbeats 900000

theorem hasDerivAt_dysonSignedRadialCurve_of_ne_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v h r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hh : 0 < h)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hr : r ≠ 0) :
    let S := dysonSignedRadialCurve W Z (stieltjesSpectralPoint u v) h
    HasDerivAt S ((h*r:ℂ)*(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (S r))⁻¹) r := by
  intro S
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  have hQ := dysonRadialPhaseParameter_pos hh hr
  have hOneW : ∀ q,Φ (W q)=Φ s+(q.val:ℂ)*(1:ℂ) := by simpa only [mul_one] using hWPhase
  have hOneZ : ∀ q,Φ (Z q)=Φ s+(q.val:ℂ)*(1:ℂ) := by simpa only [mul_one] using hZPhase
  by_cases hrNeg : r<0
  · have hEq : S =ᶠ[𝓝 r] (fun a => positiveCurveExtension Z s (dysonRadialPhaseParameter h a)) := by
      filter_upwards [Iio_mem_nhds hrNeg] with a ha
      exact if_pos ha.le
    have hOuter := hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass
      (σ := 1) (by norm_num) Z hZUpper hOneZ hQ
    have hD := hOuter.scomp r (hasDerivAt_dysonRadialPhaseParameter h r)
    have hAt := hEq.eq_of_nhds
    simpa only [Complex.ofReal_one,one_mul,real_smul,Complex.ofReal_mul,hAt] using hD.congr_of_eventuallyEq hEq
  · have hrPos : 0 < r := lt_of_le_of_ne (le_of_not_gt hrNeg) (Ne.symm hr)
    have hEq : S =ᶠ[𝓝 r] (fun a => positiveCurveExtension W s (dysonRadialPhaseParameter h a)) := by
      filter_upwards [Ioi_mem_nhds hrPos] with a ha
      exact if_neg (not_le.mpr ha)
    have hOuter := hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass
      (σ := 1) (by norm_num) W hWUpper hOneW hQ
    have hD := hOuter.scomp r (hasDerivAt_dysonRadialPhaseParameter h r)
    have hAt := hEq.eq_of_nhds
    simpa only [Complex.ofReal_one,one_mul,real_smul,Complex.ofReal_mul,hAt] using hD.congr_of_eventuallyEq hEq

end

end AggarwalHuang
