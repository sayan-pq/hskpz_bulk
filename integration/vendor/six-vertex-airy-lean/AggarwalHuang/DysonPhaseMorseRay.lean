import AggarwalHuang.DysonMorseSteepSegments

/-!
# Local steep branches parameterized by their actual phase displacement

The square-root Morse rays have exactly affine phase and converge to
the saddle. Their image displacement has an explicit square-root bound,
which supplies endpoint control for global steep-branch continuation.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

def dysonPhaseMorseRay (G : OpenPartialHomeomorph ℂ ℂ) (d : ℂ) (h q : ℝ) : ℂ :=
  G.symm ((Real.sqrt (2*q/h):ℂ)*d)

theorem dysonPhaseMorseRay_argument_mem {v h q : ℝ} (hv : 0 < v) (hh : 0 < h)
    (hq : 0 ≤ q) (hSmall : q ≤ h*(v/1600)^2/2)
    (G : OpenPartialHomeomorph ℂ ℂ) (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) :
    (Real.sqrt (2*q/h):ℂ)*d ∈ G.target := by
  apply hTarget
  rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),hd,mul_one]
  have hSq : (Real.sqrt (2*q/h))^2 ≤ (v/1600)^2 := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hq) hh.le)]
    apply (div_le_iff₀ hh).mpr
    nlinarith only [hSmall]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hSq

theorem continuousOn_dysonPhaseMorseRay {v h : ℝ} (hv : 0 < v) (hh : 0 < h)
    (G : OpenPartialHomeomorph ℂ ℂ) (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) :
    ContinuousOn (dysonPhaseMorseRay G d h) (Icc 0 (h*(v/1600)^2/2)) := by
  have hArg : Continuous (fun q : ℝ => (Real.sqrt (2*q/h):ℂ)*d) := by fun_prop
  exact G.continuousOn_symm.comp hArg.continuousOn (fun q hq =>
    dysonPhaseMorseRay_argument_mem hv hh hq.1 hq.2 G hTarget d hd)

theorem dysonPhaseMorseRay_upper {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {u v q : ℝ} (hv : 0 < v) {G : OpenPartialHomeomorph ℂ ℂ}
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (hq : 0 ≤ q)
    (hSmall : q ≤ ‖dysonSaddleHessian x u v‖*(v/1600)^2/2) :
    0 < (dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q).im := by
  have hh : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hMem := G.map_target (dysonPhaseMorseRay_argument_mem hv hh hq hSmall G hTarget d hd)
  rw [hSrc] at hMem
  have hDist := Metric.mem_ball.mp hMem
  have hIm := Complex.abs_im_le_norm (dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q-
    ((u:ℂ)+(v:ℂ)*I))
  simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,mul_one,zero_mul,zero_add] at hIm
  rw [dist_eq_norm] at hDist
  change ‖dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q-((u:ℂ)+(v:ℂ)*I)‖ < v/400 at hDist
  linarith only [(abs_le.mp hIm).1,hDist,hv]

theorem dysonPhaseMorseRay_phase {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v q σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u v*d^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ))
    (hq : 0 ≤ q) (hSmall : q ≤ ‖dysonSaddleHessian x u v‖*(v/1600)^2/2) :
    finiteDysonPhase t (dysonGraphEdge t x u v) x
        (dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q)-
      finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)=(σ*q:ℝ) := by
  have hh : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hMem := dysonPhaseMorseRay_argument_mem hv hh hq hSmall G hTarget d hd
  unfold dysonPhaseMorseRay
  rw [dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hMem,mul_pow,
    show dysonSaddleHessian x u v*((Real.sqrt (2*q/‖dysonSaddleHessian x u v‖):ℂ)^2*d^2)=
      (dysonSaddleHessian x u v*d^2)*(Real.sqrt (2*q/‖dysonSaddleHessian x u v‖):ℂ)^2 by ring,
    hDirection,←Complex.ofReal_pow,Real.sq_sqrt (by positivity : 0≤2*q/‖dysonSaddleHessian x u v‖)]
  push_cast
  field_simp [hh.ne']

theorem dysonPhaseMorseRay_ne_saddle {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v q σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (hσ : σ ≠ 0)
    (hDirection : dysonSaddleHessian x u v*d^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ))
    (hq : 0 < q) (hSmall : q ≤ ‖dysonSaddleHessian x u v‖*(v/1600)^2/2) :
    dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q ≠ ((u:ℂ)+(v:ℂ)*I) := by
  have h := dysonPhaseMorseRay_phase x ht hv hMass hG hSrc hTarget d hd hDirection hq.le hSmall
  intro he
  rw [he,sub_self] at h
  have hReal : σ*q=0 := Complex.ofReal_eq_zero.mp h.symm
  exact mul_ne_zero hσ hq.ne' hReal

theorem dysonPhaseMorseRay_displacement_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (hq : 0 ≤ q)
    (hSmall : q ≤ ‖dysonSaddleHessian x u v‖*(v/1600)^2/2) :
    ‖dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q-((u:ℂ)+(v:ℂ)*I)‖ ≤
      2*Real.sqrt (2*q/‖dysonSaddleHessian x u v‖) := by
  let s := (u:ℂ)+(v:ℂ)*I
  let ζ := (Real.sqrt (2*q/‖dysonSaddleHessian x u v‖):ℂ)*d
  have hh : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hMem : ζ ∈ G.target := dysonPhaseMorseRay_argument_mem hv hh hq hSmall G hTarget d hd
  have hs : s ∈ Metric.ball s (v/400) := by rw [Metric.mem_ball,dist_self]; positivity
  have hImg : G.symm ζ ∈ Metric.ball s (v/400) := by rw [←hSrc]; exact G.map_target hMem
  have hZero := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hArg : dysonSaddleMorseCoordinate x t u v (G.symm ζ)=ζ := by rw [←hG]; exact G.right_inv hMem
  have h := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hImg).2
  rw [hArg,hZero,sub_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),hd,mul_one] at h
  exact h

theorem tendsto_dysonPhaseMorseRay_saddle {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (d : ℂ) :
    Tendsto (dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖) (𝓝 0)
      (𝓝 ((u:ℂ)+(v:ℂ)*I)) := by
  let s := (u:ℂ)+(v:ℂ)*I
  have hZero : G s=0 := by rw [hG]; exact (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hs : s ∈ G.source := by rw [hSrc,Metric.mem_ball,dist_self]; positivity
  have hMem : (0:ℂ) ∈ G.target := hTarget (by rw [Metric.mem_closedBall,dist_self]; positivity)
  have hInv : G.symm 0=s := by rw [←hZero]; exact G.left_inv hs
  have hArg : Continuous (fun q : ℝ => (Real.sqrt (2*q/‖dysonSaddleHessian x u v‖):ℂ)*d) := by fun_prop
  have hArg0 : Tendsto (fun q : ℝ => (Real.sqrt (2*q/‖dysonSaddleHessian x u v‖):ℂ)*d) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,zero_div,Real.sqrt_zero,Complex.ofReal_zero,zero_mul] using hArg.tendsto 0
  have h := (G.continuousAt_symm hMem).tendsto.comp hArg0
  change Tendsto _ _ (𝓝 s)
  unfold dysonPhaseMorseRay
  simpa only [Function.comp_def,mul_zero,zero_div,Real.sqrt_zero,Complex.ofReal_zero,zero_mul,hInv] using h

end
end AggarwalHuang
