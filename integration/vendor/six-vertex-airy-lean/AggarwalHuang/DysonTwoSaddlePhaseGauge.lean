import AggarwalHuang.DysonGeneralHeightContour
import AggarwalHuang.DysonCountIntegratePhase
import AggarwalHuang.SmallSupportDysonTwoSaddles

/-!
# Contraction of the two-saddle kernel gauge at a crossed pole
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

/-- The real phase for one observation is minimized at its own positive
saddle among all other positive saddles of the same mass curve. -/
theorem re_finiteDysonPhase_at_two_positiveSaddles_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹) :
    (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re≤
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₁ v₁)).re := by
  have h := re_finiteDysonPhase_boundary_subordination_min_at x ht
    (dysonGraphEdge t x u₂ v₂) (dysonGraphEdge t x u₁ v₁)
  dsimp only at h
  rwa [stieltjesSubordination_at_dysonSaddle x ht hv₂ hMass₂,
    stieltjesSubordination_at_dysonSaddle x ht hv₁ hMass₁] at h

theorem dysonGraphEdge_le_of_two_positiveSaddles {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hu : u₁≤u₂) : dysonGraphEdge t x u₁ v₁≤dysonGraphEdge t x u₂ v₂ := by
  have hD₁ (i : Fin (m+1)) : 0<dysonDistanceSq (u₁-x i) v₁ := by unfold dysonDistanceSq; positivity
  have hD₂ (i : Fin (m+1)) : 0<dysonDistanceSq (u₂-x i) v₂ := by unfold dysonDistanceSq; positivity
  have h := (stieltjesBoundaryOrderIso (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m))).monotone hu
  change stieltjesBoundaryCoordinate (dysonEmpiricalLaw x : Measure ℝ) (t*criticalCount m) u₁≤
    stieltjesBoundaryCoordinate (dysonEmpiricalLaw x : Measure ℝ) (t*criticalCount m) u₂ at h
  rwa [dysonGraphEdge_eq_stieltjesBoundaryCoordinate x hv₁.le hD₁ hMass₁,
    dysonGraphEdge_eq_stieltjesBoundaryCoordinate x hv₂.le hD₂ hMass₂] at h

/-- Beyond the real saddle in the direction selected by the observation
difference, the centered two-observation exponential is contractive. -/
theorem norm_exp_twoSaddle_phase_gauge_le_one {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (w : ℂ)
    (hSign : (dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁)*(w.re-u₁)≤0) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    ‖Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w-
      finiteDysonPhase t y₁ x s₁+finiteDysonPhase t y₂ x s₂)‖≤1 := by
  intro y₁ y₂ s₁ s₂
  have hAsc := re_finiteDysonPhase_at_two_positiveSaddles_le x ht hv₁ hv₂ hMass₁ hMass₂
  have hDiff := congrArg Complex.re (finiteDysonPhase_difference_shift_observation x ht y₂ y₁ w s₁)
  simp only [Complex.sub_re,Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,stieltjesSpectralPoint_re] at hDiff
  rw [show s₁.re=u₁ from stieltjesSpectralPoint_re _ _] at hDiff
  have hLin : -(y₁-y₂)*(w.re-u₁)/t≤0 :=
    div_nonpos_of_nonpos_of_nonneg (by change -(dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂)*(w.re-u₁)≤0; nlinarith only [hSign]) ht.le
  have hLin' : 0≤(y₁-y₂)*(w.re-u₁)/t := neg_nonpos.mp (by
    simpa only [neg_mul,neg_div] using hLin)
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  simp only [Complex.add_re,Complex.sub_re]
  change (finiteDysonPhase t y₂ x s₂).re≤(finiteDysonPhase t y₂ x s₁).re at hAsc
  change (finiteDysonPhase t y₁ x w).re-(finiteDysonPhase t y₁ x s₁).re=
    ((finiteDysonPhase t y₂ x w).re-(finiteDysonPhase t y₂ x s₁).re)-
      (y₁-y₂)*(w.re-u₁)/t at hDiff
  linarith only [hAsc,hDiff,hLin']

end
end AggarwalHuang
