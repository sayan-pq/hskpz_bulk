import AggarwalHuang.DysonRadialCurveRegularity
import AggarwalHuang.DysonBoundaryGlobalPhaseCompact

/-!
# The paired global ascent has a continuously differentiable radial core
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

set_option maxHeartbeats 1200000

section Morse

variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u v : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (W Z : C(Ioi (0:ℝ),ℂ))
    (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ q,0 < (Z q).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (hWNear : ∀ q (hq : q ∈ Ioo 0 (‖dysonSaddleHessian x u v‖*(v/1600)^2/2)),
      W ⟨q,hq.1⟩=dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q)
    (hZNear : ∀ q (hq : q ∈ Ioo 0 (‖dysonSaddleHessian x u v‖*(v/1600)^2/2)),
      Z ⟨q,hq.1⟩=dysonPhaseMorseRay G (-d) ‖dysonSaddleHessian x u v‖ q)

local notation "H" => ‖dysonSaddleHessian x u v‖
local notation "s" => stieltjesSpectralPoint u v
local notation "S" => dysonSignedRadialCurve W Z s H
local notation "ray" => (fun r : ℝ => G.symm ((r:ℂ)*d))
local notation "C" => dysonSaddleMorseCoordinate x t u v
local notation "V" => (fun r : ℝ => d*(deriv C (G.symm ((r:ℂ)*d)))⁻¹)

include ht hv hMass hG hSrc hWNear hZNear in
theorem dysonSignedRadialCurve_eventuallyEq_morse : S =ᶠ[𝓝 (0:ℝ)] ray := by
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hR : 0 < v/1600 := by positivity
  have hs : s ∈ G.source := by
    change ((u:ℂ)+(v:ℂ)*I) ∈ G.source
    rw [hSrc,Metric.mem_ball,dist_self]
    positivity
  have hZero : G s=0 := by rw [hG];exact (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hInv : G.symm 0=s := by rw [←hZero];exact G.left_inv hs
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hR) hR] with r hr
  exact dysonSignedRadialCurve_eq_morse_near hH hR W Z s G d hInv hWNear hZNear (abs_lt.mpr hr)

include ht hv hMass hG hSrc hTarget hd hWUpper hZUpper hWPhase hZPhase hWNear hZNear in
theorem differentiable_dysonSignedRadialCurve : Differentiable ℝ S := by
  intro r
  by_cases hr : r=0
  · subst r
    have hRay := hasDerivAt_dysonMorse_inverse_ray x ht hv hMass hG hSrc hTarget d hd
      (q := 0) (by simp only [abs_zero];positivity)
    exact (hRay.congr_of_eventuallyEq
      (dysonSignedRadialCurve_eventuallyEq_morse x ht hv hMass hG hSrc d W Z hWNear hZNear)).differentiableAt
  · have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
    exact (hasDerivAt_dysonSignedRadialCurve_of_ne_zero x ht hv hMass hH
      W Z hWUpper hZUpper hWPhase hZPhase hr).differentiableAt

include ht hv hMass hG hSrc hTarget hd hWUpper hZUpper hWPhase hZPhase hWNear hZNear in
theorem continuous_deriv_dysonSignedRadialCurve : Continuous (deriv S) := by
  have hDiff := differentiable_dysonSignedRadialCurve x ht hv hMass hG hSrc hTarget d hd W Z
    hWUpper hZUpper hWPhase hZPhase hWNear hZNear
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r=0
  · subst r
    have hNear := dysonSignedRadialCurve_eventuallyEq_morse x ht hv hMass hG hSrc d W Z hWNear hZNear
    have hR : 0 < v/1600 := by positivity
    have hVAt : ContinuousAt V 0 :=
      (continuousOn_dysonMorse_inverse_ray_velocity x ht hv hMass hSrc hTarget d hd).continuousAt
        (Icc_mem_nhds (by simpa only [neg_div] using neg_neg_of_pos hR) hR)
    have hRayDeriv : deriv ray =ᶠ[𝓝 (0:ℝ)] V := by
      filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hR) hR] with a ha
      exact (hasDerivAt_dysonMorse_inverse_ray x ht hv hMass hG hSrc hTarget d hd
        (q := a) (abs_le.mpr ⟨by linarith only [ha.1],ha.2.le⟩)).deriv
    exact hVAt.congr_of_eventuallyEq (hNear.deriv.trans hRayDeriv)
  · let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    have hUpper : 0 < (S r).im := dysonSignedRadialCurve_upper W Z
      (by simpa only [stieltjesSpectralPoint_im] using hv) hH hWUpper hZUpper r
    have hOff : S r ≠ s := by
      intro he
      have h := dysonSignedRadialCurve_phase x t (dysonGraphEdge t x u v) W Z s hH hWPhase hZPhase r
      rw [he] at h
      have hZero : (dysonRadialPhaseParameter H r:ℂ)=0 := by linear_combination -h
      exact (dysonRadialPhaseParameter_pos hH hr).ne' (Complex.ofReal_eq_zero.mp hZero)
    have hNonzero := deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass hUpper hOff
    have hPhiAt : ContinuousAt (deriv Φ) (S r) :=
      (continuousOn_deriv_finiteDysonPhase_upper x ht (dysonGraphEdge t x u v)).continuousAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hUpper)
    have hScale : Continuous (fun a : ℝ => (H*a:ℂ)) := by fun_prop
    have hVelocityAt : ContinuousAt (fun a : ℝ => (H*a:ℂ)*(deriv Φ (S a))⁻¹) r :=
      hScale.continuousAt.mul ((hPhiAt.comp hDiff.continuous.continuousAt).inv₀ hNonzero)
    apply hVelocityAt.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hr] with a ha
    exact (hasDerivAt_dysonSignedRadialCurve_of_ne_zero x ht hv hMass hH
      W Z hWUpper hZUpper hWPhase hZPhase ha).deriv

end Morse

end

end AggarwalHuang
