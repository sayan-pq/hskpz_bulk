import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.DysonGeneralSaddleDirections

/-!
# Actual curved steep segments obtained from the Dyson Morse chart
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dysonPhaseDeriv_eq_morseCoordinate {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {w : ℂ}
    (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100)) :
    let y := dysonGraphEdge t x u v
    let C := dysonSaddleMorseCoordinate x t u v
    (w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹ =
      dysonSaddleHessian x u v*C w*deriv C w := by
  intro y C
  let s := (u:ℂ)+(v:ℂ)*I
  let H := dysonSaddleHessian x u v
  obtain ⟨hDiff,hZero,hId,hBound⟩ := dysonSaddleMorseCoordinate_properties x ht hv hMass
  have hDC := (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
  have hRight := ((hDC.pow 2).const_mul H).div_const 2
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hRight
  have hRight' : HasDerivAt (fun z => finiteDysonPhase t y x z-finiteDysonPhase t y x s)
      (H*(2*C w*deriv C w)/2) w := by
    apply hRight.congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
    exact hId z hz
  have hIm : 0 < w.im := by
    have h := Complex.abs_im_le_norm (w-s)
    rw [Complex.sub_im,show s.im = v by simp [s]] at h
    have h' := (abs_le.mp h).1
    have hw' : ‖w-s‖ < v/100 := by
      simpa only [dist_eq_norm,s] using Metric.mem_ball.mp hw
    linarith only [h',hw',hv]
  have hLeft := (hasDerivAt_finiteDysonPhase x ht y w (fun i =>
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hIm.ne')))).sub_const
        (finiteDysonPhase t y x s)
  have hEq := hLeft.unique hRight'
  convert hEq using 1
  ring

theorem dysonSaddleMorse_inverse_phase {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    {ζ : ℂ} (hζ : ζ ∈ G.target) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    finiteDysonPhase t y x (G.symm ζ)-finiteDysonPhase t y x s =
      dysonSaddleHessian x u v*ζ^2/2 := by
  intro s y
  obtain ⟨hDiff,hZero,hId,hBound⟩ := dysonSaddleMorseCoordinate_properties x ht hv hMass
  have hW : G.symm ζ ∈ Metric.ball s (v/400) := by
    rw [← hSrc]
    exact G.map_target hζ
  have hW' : G.symm ζ ∈ Metric.ball s (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm] at hW ⊢
    linarith only [hW,hv]
  have hC : dysonSaddleMorseCoordinate x t u v (G.symm ζ) = ζ := by
    rw [← hG]
    exact G.right_inv hζ
  rw [hId (G.symm ζ) hW',hC]

theorem dysonSaddleMorse_inverse_steep_phases {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    ∃ (G : OpenPartialHomeomorph ℂ ℂ) (b c : ℂ),
      (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v ∧
      G.source = Metric.ball s (v/400) ∧ Metric.closedBall 0 (v/1600) ⊆ G.target ∧
      DifferentiableOn ℂ G.symm G.target ∧ G s = 0 ∧
      ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ b = I*c ∧
      (∀ q : ℝ, |q| ≤ v/1600 →
        finiteDysonPhase t y x (G.symm ((q:ℂ)*b))-finiteDysonPhase t y x s =
          -((‖dysonSaddleHessian x u v‖*q^2/2:ℝ):ℂ)) ∧
      (∀ q : ℝ, |q| ≤ v/1600 →
        finiteDysonPhase t y x (G.symm ((q:ℂ)*c))-finiteDysonPhase t y x s =
          ((‖dysonSaddleHessian x u v‖*q^2/2:ℝ):ℂ)) := by
  intro s y
  obtain ⟨G,hG,hSrc,hTarget,hDiff,hZero⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,hb,hc,hDes,hAsc,hOrth⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  refine ⟨G,b,c,hG,hSrc,hTarget,hDiff,hZero,hb,hc,hOrth,?_,?_⟩
  · intro q hq
    have hMem : (q:ℂ)*b ∈ G.target := hTarget (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hb,mul_one]
      exact hq)
    rw [dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hMem,mul_pow,
      show dysonSaddleHessian x u v*((q:ℂ)^2*b^2) =
        (dysonSaddleHessian x u v*b^2)*(q:ℂ)^2 by ring,hDes]
    push_cast
    ring
  · intro q hq
    have hMem : (q:ℂ)*c ∈ G.target := hTarget (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hc,mul_one]
      exact hq)
    rw [dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hMem,mul_pow,
      show dysonSaddleHessian x u v*((q:ℂ)^2*c^2) =
        (dysonSaddleHessian x u v*c^2)*(q:ℂ)^2 by ring,hAsc]
    push_cast
    ring

/-- The velocity used in the curved count integral is the actual derivative of
the inverse-chart ray. -/
theorem hasDerivAt_dysonMorse_inverse_ray {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b : ℂ) (hb : ‖b‖ = 1) {q : ℝ} (hq : |q| ≤ v/1600) :
    let C := dysonSaddleMorseCoordinate x t u v
    HasDerivAt (fun r : ℝ => G.symm ((r:ℂ)*b))
      (b*(deriv C (G.symm ((q:ℂ)*b)))⁻¹) q := by
  intro C
  have hMem : (q:ℂ)*b ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hb,mul_one]
    exact hq)
  have hD := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hMem).1
  have hRay := (hasDerivAt_id q).ofReal_comp.mul_const b
  simpa only [C,id_eq,Function.comp_def,Complex.ofReal_one,one_mul,smul_eq_mul] using hD.scomp q hRay

end
end AggarwalHuang
