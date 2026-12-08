import AggarwalHuang.DysonBandInversePhaseDerivative
import AggarwalHuang.PuncturedUpperHalfPlanePairBound

/-!
# Inverse phase bounds for conjugate pole pairs

The upper-half-plane form of Schwarz's lemma directly controls the true
inverse gradients. Opposite half-planes supply the required pole distance
without a cross-observation phase-gap hypothesis.
-/

namespace AggarwalHuang

open Complex Set Metric
open scoped ComplexConjugate

noncomputable section

theorem upperHalfPlane_derivative_bound_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hUpper : ∀ z ∈ ball c R,0 < (f z).im) : R*‖deriv f c‖ ≤ 2*(f c).im := by
  let L (z : ℂ) := I*f z
  have hL : DifferentiableOn ℂ L (ball c R) := hf.const_mul I
  have hLeft (z : ℂ) (hz : z ∈ ball c R) : (L z).re < 0 := by
    dsimp only [L]
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
    exact neg_neg_of_pos (hUpper z hz)
  have h := leftHalfPlane_derivative_bound_on_ball hR hL hLeft
  have hD := ((hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt.const_mul I).deriv
  change deriv L c=I*deriv f c at hD
  rw [hD,norm_mul,Complex.norm_I,one_mul] at h
  simpa only [L,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,mul_neg,neg_mul,neg_neg] using h

theorem dyson_inverse_phase_gradient_height_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ) {w : ℂ} (hw : 0 < w.im)
    (hR : 0 < R)
    (hMargin : R+|(finiteDysonPhase t (dysonGraphEdge t x u v) x w).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hCritical : R ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖) :
    R*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖ ≤ 2*w.im := by
  let E := dysonGraphEdge t x u v
  let c := finiteDysonPhase t E x w
  obtain ⟨W,hW,hUpper,-,hDeriv,hDiff,-⟩ :=
    exists_dysonComplexPhase_inverse_ball_of_band_margin x ht hv hMass k hw hR hMargin hCritical
  have h := upperHalfPlane_derivative_bound_on_ball hR hDiff hUpper
  have hD : deriv W c=(deriv (finiteDysonPhase t E x) w)⁻¹ := by
    have hDC := (hDeriv c (mem_ball_self hR)).deriv
    rwa [hW] at hDC
  rwa [hD,hW] at h

theorem dyson_mixed_inverse_phase_gradient_cross_pair_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ R S : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ) {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hR : 0 < R) (hS : 0 < S)
    (hMargin₁ : R+|(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
    (hMargin₂ : S+|(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/2)
    (hCritical₁ : R ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x w-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)‖)
    (hCritical₂ : S ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖) :
    R*S*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) w)⁻¹‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/‖w-conj z‖^2 ≤ 1 := by
  have hA := dyson_inverse_phase_gradient_height_bound x ht hv₁ hMass₁ k₁ hw hR hMargin₁ hCritical₁
  have hB := dyson_inverse_phase_gradient_height_bound x ht hv₂ hMass₂ k₂ hz hS hMargin₂ hCritical₂
  have hProd := mul_le_mul hA hB (mul_nonneg hS.le (norm_nonneg _)) (mul_nonneg (by norm_num) hw.le)
  have hSq := upperHalfPlane_norm_square_gap w z
  have hDen : 0 < ‖w-conj z‖^2 := by
    nlinarith only [hSq,sq_nonneg ‖w-z‖,mul_pos hw hz]
  apply (div_le_one hDen).mpr
  nlinarith only [hProd,hSq,sq_nonneg ‖w-z‖]

end
end AggarwalHuang
