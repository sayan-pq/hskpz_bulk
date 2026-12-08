import AggarwalHuang.DysonComplexPhaseInverseBall

/-!
# Actual inverse-phase derivative estimates with an explicit phase-band margin
-/

namespace AggarwalHuang

open Complex Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

theorem exists_dysonComplexPhase_inverse_ball_of_band_margin {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    {w : ℂ} (hw : 0 < w.im)
    (hR : 0 < R)
    (hBand : R+|(finiteDysonPhase t (dysonGraphEdge t x u v) x w).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hCritical : R ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖) :
    let E := dysonGraphEdge t x u v
    let c := finiteDysonPhase t E x w
    ∃ W : ℂ → ℂ,W c=w ∧ (∀ z ∈ ball c R,0 < (W z).im) ∧
      (∀ z ∈ ball c R,finiteDysonPhase t E x (W z)=z) ∧
      (∀ z ∈ ball c R,HasDerivAt W (deriv (finiteDysonPhase t E x) (W z))⁻¹ z) ∧
      DifferentiableOn ℂ W (ball c R) ∧ Set.InjOn W (ball c R) := by
  intro E c
  have hB (z : ℂ) (hz : z ∈ ball c R) : |z.im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := by
    have hNorm : ‖z-c‖ < R := by simpa only [mem_ball,dist_eq_norm] using hz
    have hIm : |z.im-c.im| ≤ ‖z-c‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z-c)
    have hTriangle := abs_sub_le z.im c.im (Real.pi*((k:ℝ)+1/2))
    exact hTriangle.trans ((add_le_add_left (hIm.trans hNorm.le) _).trans hBand)
  have hAvoid : finiteDysonPhase t E x (stieltjesSpectralPoint u v) ∉ ball c R := by
    intro he
    have hNorm : ‖c-finiteDysonPhase t E x (stieltjesSpectralPoint u v)‖ < R := by
      simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using he
    exact (not_lt_of_ge hCritical) hNorm
  exact exists_dysonComplexPhase_holomorphic_section x ht hv hMass k isOpen_ball (convex_ball c R)
    hB hAvoid hw (mem_ball_self hR)

theorem dyson_inverse_phase_derivative_punctured_bound_of_band_margin {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hR : 0 < R)
    (hBand : R+|(finiteDysonPhase t (dysonGraphEdge t x u v) x w).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (hCritical : R ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖)
    (hOpposite : R ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x z‖) :
    R*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖*(2*z.im)/
      (‖w-z‖*‖w-conj z‖) ≤ 2*Real.log (‖w-conj z‖/‖w-z‖) := by
  let E := dysonGraphEdge t x u v
  let c := finiteDysonPhase t E x w
  obtain ⟨W,hW,hUpper,hRight,hDeriv,hDiff,-⟩ :=
    exists_dysonComplexPhase_inverse_ball_of_band_margin x ht hv hMass k hw hR hBand hCritical
  have hOmit (q : ℂ) (hq : q ∈ ball c R) : W q ≠ z := by
    intro he
    have hPhase := hRight q hq
    rw [he] at hPhase
    have hNorm : ‖c-finiteDysonPhase t E x z‖ < R := by
      rw [hPhase]
      simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hq
    exact (not_lt_of_ge hOpposite) hNorm
  have h := puncturedUpperHalfPlane_derivative_bound hR hDiff hz hUpper hOmit
  have hD : deriv W c=(deriv (finiteDysonPhase t E x) w)⁻¹ := by
    have hDC := (hDeriv c (mem_ball_self hR)).deriv
    rwa [hW] at hDC
  rwa [hD,hW] at h

end
end AggarwalHuang
