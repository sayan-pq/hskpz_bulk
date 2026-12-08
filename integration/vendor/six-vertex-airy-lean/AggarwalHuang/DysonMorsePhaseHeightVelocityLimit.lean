import AggarwalHuang.DysonMorseHeightVelocityLimit

/-! # Height-normalized phase velocity at the square-root saddle endpoint -/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem descent_direction_im_ne_zero {H d : ℂ} (hH : 0 < H.re) (hd : ‖d‖=1)
    (hDirection : H*d^2= -(‖H‖:ℂ)) : d.im ≠ 0 := by
  intro hIm
  have hNorm : d.re*d.re+d.im*d.im=1 := by
    simpa only [Complex.normSq_apply,hd,one_pow] using Complex.normSq_eq_norm_sq d
  simp only [hIm,zero_mul,add_zero] at hNorm
  have hReal := congrArg Complex.re hDirection
  simp only [pow_two,Complex.mul_re,Complex.mul_im,hIm,zero_mul,mul_zero,add_zero,
    sub_zero,Complex.neg_re,Complex.ofReal_re] at hReal
  rw [hNorm] at hReal
  linarith only [hReal,hH,norm_nonneg H]

theorem tendsto_heightNormalized_phase_descent_velocity_on_morseRay {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (d : ℂ) (hd : ‖d‖=1)
    (hIm : d.im ≠ 0)
    (hDirection : dysonSaddleHessian x u v*d^2= -(‖dysonSaddleHessian x u v‖:ℂ)) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let W := dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖
    Tendsto (fun q : ℝ => (-(deriv Φ (W q))⁻¹)/(((-(deriv Φ (W q))⁻¹).im:ℝ):ℂ))
      (𝓝[>] 0) (𝓝 (d/(d.im:ℂ))) := by
  intro Φ W
  let H := ‖dysonSaddleHessian x u v‖
  let R (q : ℝ) := Real.sqrt (2*q/H)
  let C := dysonSaddleMorseCoordinate x t u v
  let V (r : ℝ) := d*(deriv C (G.symm ((r:ℂ)*d)))⁻¹
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hQ : 0 < H*(v/1600)^2/2 := by positivity
  have hRC : Continuous R := by dsimp only [R]; fun_prop
  have hR : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [R,mul_zero,zero_div,Real.sqrt_zero] using
      (hRC.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hV := tendsto_dysonMorse_heightNormalized_ray_velocity x ht hv hMass hG hSrc hTarget d hd hIm
  have hComp := hV.comp hR
  apply hComp.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hQ)] with q hq hSmall
  have hq' : 0 < q := hq
  have hSmall' : q < H*(v/1600)^2/2 := hSmall
  have hRP : 0 < R q := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hq') hH)
  have hRSq : (R q)^2 ≤ (v/1600)^2 := by
    dsimp only [R]
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hq'.le) hH.le)]
    apply (div_le_iff₀ hH).mpr
    nlinarith only [hSmall']
  have hRSmall : R q ≤ v/1600 := (sq_le_sq₀ hRP.le (by positivity)).mp hRSq
  have hEq := heightNormalized_phase_descent_eq_morse_ray_velocity x ht hv hMass hG hSrc hTarget
    d hd hDirection hRP hRSmall
  dsimp only at hEq
  exact hEq.symm

theorem tendsto_heightNormalized_global_descent_velocity_of_morse_agreement
    {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (d : ℂ) (hd : ‖d‖=1)
    (hDirection : dysonSaddleHessian x u v*d^2= -(‖dysonSaddleHessian x u v‖:ℂ))
    (W : Ioi (0:ℝ) → ℂ)
    (hAgreement : ∃ Q : ℝ,0 < Q ∧ ∀ q : Ioi (0:ℝ),q.val < Q →
      W q=dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q.val) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    Tendsto (fun q : Ioi (0:ℝ) => (-(deriv Φ (W q))⁻¹)/(((-(deriv Φ (W q))⁻¹).im:ℝ):ℂ))
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (d/(d.im:ℂ))) := by
  intro Φ
  have hIm := descent_direction_im_ne_zero (dysonSaddleHessian_re_pos x u hv) hd hDirection
  have hLocal := tendsto_heightNormalized_phase_descent_velocity_on_morseRay x ht hv hMass
    hG hSrc hTarget d hd hIm hDirection
  let L := comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)
  have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) L (𝓝[>] 0) := by
    change Tendsto _ _ ((𝓝 (0:ℝ)) ⊓ 𝓟 (Ioi 0))
    exact tendsto_inf.mpr ⟨tendsto_comap,tendsto_principal.mpr (Eventually.of_forall fun q => q.prop)⟩
  have h := hLocal.comp hVal
  obtain ⟨Q,hQ,hAgree⟩ := hAgreement
  apply h.congr'
  have hVal0 : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) L (𝓝 0) := tendsto_comap
  filter_upwards [hVal0.eventually (Iio_mem_nhds hQ)] with q hq
  dsimp only [Function.comp_apply]
  rw [hAgree q hq]

end
end AggarwalHuang
