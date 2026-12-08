import AggarwalHuang.DysonMorseContourArcs
import AggarwalHuang.DysonPhaseMorseRay
import AggarwalHuang.DysonMorseComplementGradientEnds

/-!
# Height-normalized velocity at the saddle

The actual Morse coordinate has derivative one at the saddle. Thus
the inverse-ray velocity tends to its direction, and normalization by
the imaginary velocity has a finite limit whenever that direction is
not real. Opposite directions yield the same normalized limit.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem hasDerivAt_dysonSaddleMorseCoordinate_saddle {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) :
    HasDerivAt (dysonSaddleMorseCoordinate x t u v) 1 ((u:ℂ)+(v:ℂ)*I) := by
  let s := (u:ℂ)+(v:ℂ)*I
  let Q := dysonSaddlePhaseQuotient x t u v
  obtain ⟨hDiff,hQ,-,-⟩ := dysonSaddlePhaseQuotient_properties x ht hv hMass
  change Q s=1 at hQ
  have hs : s ∈ Metric.ball s (v/2) := Metric.mem_ball_self (by positivity)
  have hD := (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hs)).hasDerivAt
  have hSlit : Q s ∈ Complex.slitPlane := by rw [hQ]; exact Complex.one_mem_slitPlane
  have hRoot := (hasDerivAt_halfLogRoot hSlit).comp s hD
  have h := ((hasDerivAt_id s).sub_const s).mul hRoot
  simp only [Function.comp_apply,id_eq,sub_self,zero_mul,one_mul,add_zero] at h
  change HasDerivAt (fun w => (w-s)*halfLogRoot (Q w)) (halfLogRoot (Q s)) s at h
  rw [hQ] at h
  change HasDerivAt (fun w => (w-s)*halfLogRoot (Q w)) 1 s
  simpa only [halfLogRoot,Complex.log_one,zero_div,Complex.exp_zero] using h

theorem tendsto_dysonMorse_ray_velocity_direction {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (d : ℂ) (hd : ‖d‖=1) :
    Tendsto (fun r : ℝ => d*(deriv (dysonSaddleMorseCoordinate x t u v)
      (G.symm ((r:ℂ)*d)))⁻¹) (𝓝 0) (𝓝 d) := by
  let s := (u:ℂ)+(v:ℂ)*I
  let C := dysonSaddleMorseCoordinate x t u v
  have hC := continuousOn_dysonMorse_inverse_ray_velocity x ht hv hMass hSrc hTarget d hd
  have hN : Icc (-v/1600) (v/1600) ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by linarith only [hv]) (by positivity)
  have hAt := hC.continuousAt hN
  have hs : s ∈ G.source := by rw [hSrc]; exact Metric.mem_ball_self (by positivity)
  have hZero : G s=0 := by rw [hG]; exact (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hInv : G.symm 0=s := by rw [←hZero]; exact G.left_inv hs
  have hDC := (hasDerivAt_dysonSaddleMorseCoordinate_saddle x ht hv hMass).deriv
  change deriv (dysonSaddleMorseCoordinate x t u v) s=1 at hDC
  simpa only [Complex.ofReal_zero,zero_mul,hInv,hDC,inv_one,mul_one] using hAt.tendsto

theorem tendsto_dysonMorse_heightNormalized_ray_velocity {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (d : ℂ) (hd : ‖d‖=1)
    (hIm : d.im ≠ 0) :
    let C := dysonSaddleMorseCoordinate x t u v
    let V (r : ℝ) := d*(deriv C (G.symm ((r:ℂ)*d)))⁻¹
    Tendsto (fun r : ℝ => V r/((V r).im:ℂ)) (𝓝 0) (𝓝 (d/(d.im:ℂ))) := by
  intro C V
  have hV := tendsto_dysonMorse_ray_velocity_direction x ht hv hMass hG hSrc hTarget d hd
  have hImV := Complex.continuous_im.continuousAt.tendsto.comp hV
  exact hV.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hImV)
    (Complex.ofReal_ne_zero.mpr hIm)

theorem heightNormalized_neg_direction (d : ℂ) :
    (-d)/(((-d).im:ℝ):ℂ)=d/(d.im:ℂ) := by
  rw [Complex.neg_im,Complex.ofReal_neg,neg_div_neg_eq]

theorem heightNormalized_div_real (z : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (z/(r:ℂ))/(((z/(r:ℂ)).im:ℝ):ℂ)=z/(z.im:ℂ) := by
  rw [Complex.div_ofReal_im,Complex.ofReal_div]
  by_cases hz : z.im=0
  · simp only [hz,Complex.ofReal_zero,zero_div,div_zero]
  · field_simp [Complex.ofReal_ne_zero.mpr hr,Complex.ofReal_ne_zero.mpr hz]

theorem heightNormalized_phase_descent_eq_morse_ray_velocity {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (d : ℂ) (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u v*d^2= -(‖dysonSaddleHessian x u v‖:ℂ))
    (hr : 0 < r) (hSmall : r ≤ v/1600) :
    let C := dysonSaddleMorseCoordinate x t u v
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let w := G.symm ((r:ℂ)*d)
    let V := d*(deriv C w)⁻¹
    (-(deriv Φ w)⁻¹)/(((-(deriv Φ w)⁻¹).im:ℝ):ℂ)=V/((V.im:ℝ):ℂ) := by
  intro C Φ w V
  let s := (u:ℂ)+(v:ℂ)*I
  let H := dysonSaddleHessian x u v
  let D := deriv Φ w
  let A := ‖H‖*r
  have hArg : (r:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hr.le,hd,mul_one]
    exact hSmall)
  have hw : w ∈ Metric.ball s (v/400) := by rw [←hSrc]; exact G.map_target hArg
  have hwBig : w ∈ Metric.ball s (v/100) := Metric.mem_ball.mpr (by
    have h := Metric.mem_ball.mp hw
    linarith only [h,hv])
  have hUpper : 0 < w.im := by
    have h := Complex.abs_im_le_norm (w-s)
    rw [Complex.sub_im,show s.im=v by simp [s]] at h
    have hDist := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hDist
    linarith only [(abs_le.mp h).1,hDist,hv]
  have hCw : C w=(r:ℂ)*d := by
    change dysonSaddleMorseCoordinate x t u v w=_
    rw [←hG]
    exact G.right_inv hArg
  have hJ : deriv C w ≠ 0 := by
    have h := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hw
    change ‖deriv C w-1‖ ≤ (1/8:ℝ) at h
    intro he
    rw [he,zero_sub,norm_neg,norm_one] at h
    norm_num at h
  have hD : D=H*C w*deriv C w := by
    change deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w=_
    rw [deriv_finiteDysonPhase_eq_phaseGradient_upper x ht _ hUpper]
    exact dysonPhaseDeriv_eq_morseCoordinate x ht hv hMass hwBig
  have hProd : D*V= -(A:ℂ) := by
    rw [hD,hCw]
    change H*((r:ℂ)*d)*deriv C w*(d*(deriv C w)⁻¹)=_ 
    calc
      _ = (H*d^2)*(r:ℂ) := by field_simp [hJ]
      _ = _ := by rw [hDirection]; dsimp only [A]; push_cast; ring
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hA : 0 < A := mul_pos hH hr
  have hDNe : D ≠ 0 := by
    intro he
    rw [he,zero_mul] at hProd
    exact (Complex.ofReal_ne_zero.mpr hA.ne') (neg_eq_zero.mp hProd.symm)
  have hVel : -D⁻¹=V/(A:ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hA.ne')).mpr
    have hAeq : (A:ℂ)= -(D*V) := by rw [hProd,neg_neg]
    rw [hAeq]
    calc
      _ = D⁻¹*(D*V) := by ring
      _ = V := by rw [←mul_assoc,inv_mul_cancel₀ hDNe,one_mul]
  change (-D⁻¹)/(((-D⁻¹).im:ℝ):ℂ)=_
  rw [hVel,heightNormalized_div_real V hA.ne']

end
end AggarwalHuang
