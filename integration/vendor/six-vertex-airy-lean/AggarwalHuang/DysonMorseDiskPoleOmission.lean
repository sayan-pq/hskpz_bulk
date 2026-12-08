import AggarwalHuang.MorseDiskPoleOmission
import AggarwalHuang.DysonMorseSteepSegments

/-!
# Pole omission for actual local inverse Dyson Morse charts

The target-ball estimate keeps the entire complex parameter disk inside
the genuine inverse chart. Holomorphicity, upper image and the exact
quadratic phase identity are derived from the chart itself.
-/
namespace AggarwalHuang
open Set Metric Complex
open scoped ComplexConjugate
noncomputable section

theorem dysonMorse_disk_argument_mem {G : OpenPartialHomeomorph ℂ ℂ}
    {v R : ℝ} {p d ζ : ℂ}
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    (hSmall : (‖p‖+R)*‖d‖ ≤ v/1600) (hζ : ζ ∈ ball p R) : ζ*d ∈ G.target := by
  have hNorm : ‖ζ‖ ≤ ‖p‖+R := by
    have h := norm_add_le (ζ-p) p
    rw [sub_add_cancel] at h
    have hDist : ‖ζ-p‖ < R := by simpa only [Metric.mem_ball,dist_eq_norm] using hζ
    linarith only [h,hDist]
  apply hTarget
  rw [mem_closedBall,dist_zero_right,norm_mul]
  exact (mul_le_mul_of_nonneg_right hNorm (norm_nonneg d)).trans hSmall

/-- A convenient numerical containment condition for the local
near--far disk, allowing the direction norm up to `8/7`. -/
theorem dysonMorse_disk_containment_of_small_scale {v r : ℝ} {p d : ℂ}
    (hr : 0 ≤ r) (hP : ‖p‖ ≤ 10*r) (hd : ‖d‖ ≤ 8/7)
    (hSmall : r ≤ v/25600) : (‖p‖+r)*‖d‖ ≤ v/1600 := by
  have h := mul_le_mul (show ‖p‖+r ≤ 11*r by linarith only [hP]) hd
    (norm_nonneg d) (show 0 ≤ 11*r by positivity)
  nlinarith only [h,hSmall,hr]

theorem dysonMorse_inverse_disk_data {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target) {p d : ℂ}
    (hSmall : (‖p‖+R)*‖d‖ ≤ v/1600) :
    let f := fun ζ : ℂ => G.symm (ζ*d)
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := (u:ℂ)+(v:ℂ)*I
    DifferentiableOn ℂ f (ball p R) ∧ (∀ ζ ∈ ball p R,0 < (f ζ).im) ∧
      (∀ ζ ∈ ball p R,Φ (f ζ)=Φ s+(dysonSaddleHessian x u v*d^2/2)*ζ^2) := by
  intro f Φ s
  have hArg (ζ : ℂ) (hζ : ζ ∈ ball p R) : ζ*d ∈ G.target :=
    dysonMorse_disk_argument_mem hTarget hSmall hζ
  refine ⟨?_,?_,?_⟩
  · intro ζ hζ
    have hD := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc (hArg ζ hζ)).1
    exact (hD.comp ζ ((hasDerivAt_id ζ).mul_const d)).differentiableAt.differentiableWithinAt
  · intro ζ hζ
    have hMem := G.map_target (hArg ζ hζ)
    rw [hSrc] at hMem
    have hDist : ‖f ζ-s‖ < v/400 := by
      simpa only [f,s,dist_eq_norm] using Metric.mem_ball.mp hMem
    have hIm := Complex.abs_im_le_norm (f ζ-s)
    rw [Complex.sub_im,show s.im=v by simp [s]] at hIm
    linarith only [hDist,(abs_le.mp hIm).1,hv]
  · intro ζ hζ
    have h := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc (hArg ζ hζ)
    change Φ (f ζ)-Φ s=dysonSaddleHessian x u v*(ζ*d)^2/2 at h
    linear_combination h

theorem dysonMorse_inverse_disk_puncturedUpperHalfPlane_derivative_bound
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v R : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ} (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target) {p d z : ℂ}
    (hR : 0 < R) (hd : d ≠ 0) (hz : 0 < z.im)
    (hSmall : (‖p‖+R)*‖d‖ ≤ v/1600)
    (hGap : ‖finiteDysonPhase t (dysonGraphEdge t x u v) x z-
        finiteDysonPhase t (dysonGraphEdge t x u v) x (G.symm (p*d))‖ ≥
      ‖dysonSaddleHessian x u v*d^2/2‖*R*(2*‖p‖+R)) :
    R*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*(2*z.im)/
        (‖G.symm (p*d)-z‖*‖G.symm (p*d)-conj z‖) ≤
      2*Real.log (‖G.symm (p*d)-conj z‖/‖G.symm (p*d)-z‖) := by
  obtain ⟨hDiff,hUpper,hPhase⟩ := dysonMorse_inverse_disk_data x ht hv hMass hG hSrc hTarget hSmall
  have hH : dysonSaddleHessian x u v ≠ 0 := by
    intro he
    have h := dysonSaddleHessian_re_pos x u hv
    rw [he,Complex.zero_re] at h
    exact (lt_irrefl 0) h
  have hκ : dysonSaddleHessian x u v*d^2/(2:ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero hH (pow_ne_zero 2 hd)) (by norm_num)
  exact quadratic_phase_disk_puncturedUpperHalfPlane_derivative_bound hR hκ hDiff hUpper hz hPhase hGap

theorem dysonMorse_inverse_disk_puncturedUpperHalfPlane_derivative_bound_of_scale
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v r ε : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ} (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target) {p d z : ℂ}
    (hr : 0 < r) (hd : d ≠ 0) (hz : 0 < z.im)
    (hSmall : (‖p‖+r)*‖d‖ ≤ v/1600) (hP : ‖p‖ ≤ 10*r)
    (hScale : ‖dysonSaddleHessian x u v*d^2/2‖*r^2=ε)
    (hGap : 50*ε ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u v) x z-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (G.symm (p*d))‖) :
    r*‖deriv (fun ζ : ℂ => G.symm (ζ*d)) p‖*(2*z.im)/
        (‖G.symm (p*d)-z‖*‖G.symm (p*d)-conj z‖) ≤
      2*Real.log (‖G.symm (p*d)-conj z‖/‖G.symm (p*d)-z‖) := by
  obtain ⟨hDiff,hUpper,hPhase⟩ := dysonMorse_inverse_disk_data x ht hv hMass hG hSrc hTarget hSmall
  have hH : dysonSaddleHessian x u v ≠ 0 := by
    intro he
    have h := dysonSaddleHessian_re_pos x u hv
    rw [he,Complex.zero_re] at h
    exact (lt_irrefl 0) h
  have hκ : dysonSaddleHessian x u v*d^2/(2:ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero hH (pow_ne_zero 2 hd)) (by norm_num)
  exact quadratic_phase_disk_puncturedUpperHalfPlane_derivative_bound_of_scale
    hr hκ hDiff hUpper hz hPhase hP hScale hGap

end
end AggarwalHuang
