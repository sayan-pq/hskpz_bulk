import AggarwalHuang.DysonMorseNativeCoordinate

/-!
# Exact phase Jacobians of the actual nonunit Morse rays

Differentiating the genuine quadratic normal form identifies the radial
velocity with the inverse phase gradient. Its norm is the precise
Jacobian factor for the quadratic phase substitution.
-/
namespace AggarwalHuang
open Set Complex Filter
open scoped Topology
noncomputable section

theorem dysonMorseRay_phase_derivative_identity_on_target {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v p : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) (d : ℂ)
    (hArg : (p:ℂ)*d ∈ G.target) :
    deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (dysonMorseRay G d p)*
        deriv (dysonMorseRay G d) p=dysonSaddleHessian x u v*d^2*(p:ℂ) := by
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := (u:ℂ)+(v:ℂ)*I
  let H := dysonSaddleHessian x u v
  let ray := dysonMorseRay G d
  have hMem : ray p ∈ Metric.ball s (v/400) := by
    rw [←hSrc]
    exact G.map_target hArg
  have hUpper : 0 < (ray p).im := by
    have hDist : ‖ray p-s‖ < v/400 := by
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hMem
    have hIm := Complex.abs_im_le_norm (ray p-s)
    rw [Complex.sub_im,show s.im=v by simp [s]] at hIm
    linarith only [hDist,(abs_le.mp hIm).1,hv]
  have hSlit (i : Fin n) : ray p-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hUpper.ne'))
  have hΦ : HasDerivAt Φ (deriv Φ (ray p)) (ray p) :=
    (hasDerivAt_finiteDysonPhase x ht (dysonGraphEdge t x u v) (ray p) hSlit).differentiableAt.hasDerivAt
  have hRay : HasDerivAt ray (deriv ray p) p :=
    hasDerivAt_dysonMorseRay_on_target x ht hv hMass hG hSrc d hArg
  have hComp : HasDerivAt (fun r : ℝ => Φ (ray r)) (deriv ray p*deriv Φ (ray p)) p := by
    simpa only [Function.comp_def,smul_eq_mul] using hΦ.scomp p hRay
  have hPoly : HasDerivAt (fun r : ℝ => Φ s+(H*d^2/2)*(r:ℂ)^2) (H*d^2*(p:ℂ)) p := by
    have h := ((((hasDerivAt_id p).ofReal_comp).pow 2).const_mul (H*d^2/2)).const_add (Φ s)
    convert h using 1
    · rfl
    · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Complex.ofReal_one,mul_one,id_eq]
      ring
  have hNearArg : ∀ᶠ r : ℝ in 𝓝 p,(r:ℂ)*d ∈ G.target :=
    (show Continuous (fun r : ℝ => (r:ℂ)*d) by fun_prop).continuousAt.preimage_mem_nhds
      (G.open_target.mem_nhds hArg)
  have hEq : (fun r : ℝ => Φ (ray r)) =ᶠ[𝓝 p] (fun r : ℝ => Φ s+(H*d^2/2)*(r:ℂ)^2) := by
    filter_upwards [hNearArg] with r hr
    have h := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hr
    change Φ (ray r)-Φ s=H*((r:ℂ)*d)^2/2 at h
    linear_combination h
  have hActual : HasDerivAt (fun r : ℝ => Φ (ray r)) (H*d^2*(p:ℂ)) p :=
    hPoly.congr_of_eventuallyEq hEq
  have hUnique := hComp.unique hActual
  change deriv Φ (ray p)*deriv ray p=H*d^2*(p:ℂ)
  simpa only [mul_comm] using hUnique

theorem norm_dysonMorseRay_deriv_eq_phaseInverseGradient_on_target
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v p σ K : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ} (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) (d : ℂ)
    (hArg : (p:ℂ)*d ∈ G.target) (hK : 0 < K) (hσ : σ=1 ∨ σ= -1)
    (hDirection : dysonSaddleHessian x u v*d^2=((σ*K:ℝ):ℂ)) (hp : p ≠ 0) :
    ‖deriv (dysonMorseRay G d) p‖=K * |p| *
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (dysonMorseRay G d p))⁻¹‖ := by
  have hIdentity := dysonMorseRay_phase_derivative_identity_on_target x ht hv hMass hG hSrc d hArg
  rw [hDirection] at hIdentity
  have hNorm := congrArg norm hIdentity
  have hσAbs : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hσAbs,abs_of_pos hK,one_mul] at hNorm
  have hNonzero : ‖deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (dysonMorseRay G d p)‖ ≠ 0 := by
    intro hZero
    rw [hZero,zero_mul] at hNorm
    exact (mul_pos hK (abs_pos.mpr hp)).ne' hNorm.symm
  rw [norm_inv,←div_eq_mul_inv]
  apply (eq_div_iff hNonzero).mpr
  nlinarith only [hNorm]

/-- The physical box conditions discharge the inverse-chart target
membership for the exact norm Jacobian. -/
theorem norm_dysonMorseRay_deriv_eq_phaseInverseGradient {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v ρ p σ K : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d : ℂ}
    (hd : ‖d‖ ≤ 8/7) (hρ : ρ ≤ v/6400) (hp : |p| ≤ ρ)
    (hK : 0 < K) (hσ : σ=1 ∨ σ= -1)
    (hDirection : dysonSaddleHessian x u v*d^2=((σ*K:ℝ):ℂ)) (hpNe : p ≠ 0) :
    ‖deriv (dysonMorseRay G d) p‖=K * |p| *
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (dysonMorseRay G d p))⁻¹‖ :=
  norm_dysonMorseRay_deriv_eq_phaseInverseGradient_on_target x ht hv hMass hG hSrc d
    (dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρ hp).1 hK hσ hDirection hpNe

end
end AggarwalHuang
