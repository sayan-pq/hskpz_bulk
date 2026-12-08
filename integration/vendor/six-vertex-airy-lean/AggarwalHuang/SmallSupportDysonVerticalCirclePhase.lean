import AggarwalHuang.CriticalVerticalPhase
import AggarwalHuang.SmallSupportDysonBulkPhase

/-!
# The full two-observation vertical and circular Gaussian phase bound
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem norm_exp_smallSupport_vertical_circle_twoSaddles_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ r a : ℝ} (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : 0≤r) (hrHi : r≤2) (hCenter : u₂^2+v₂^2=r^2)
    (ha : a≠0) (z : ℂ) (hz : ‖z‖=r) :
    let N := criticalCount m
    let t := N⁻¹
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖Complex.exp ((finiteDysonPhase t y₁ x (verticalLinePoint u₁ a)-
      finiteDysonPhase t y₁ x (verticalLinePoint u₁ v₁))-
      (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x (verticalLinePoint u₂ v₂)))‖≤
      Real.exp (-(N*v₁^2/64)*(|a|-v₁)^2-(N/2)*(z.re-u₂)^2) := by
  intro N t y₁ y₂
  have hW := critical_finiteDysonPhase_vertical_gaussian_le x hv₁ hMass₁ ha y₁
  have hCircle : z.re^2+z.im^2=r^2 := by
    have h := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at h
    simpa only [pow_two] using h.symm
  have hD (i : Fin (m+1)) : 0<dysonDistanceSq (u₂-x i) v₂ :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv₂)
  have hZ := smallSupport_dysonBulkPhase_circle hx hr hrHi hCenter hCircle hD hMass₂
  dsimp only at hZ
  have hPoint : ((z.re:ℂ)+Complex.I*(z.im:ℂ))=z := by
    rw [mul_comm Complex.I,Complex.re_add_im]
  rw [dysonHeightPhase_eq_phase_re,dysonHeightPhase_eq_phase_re,hPoint] at hZ
  rw [show ((u₂:ℂ)+Complex.I*(v₂:ℂ))=verticalLinePoint u₂ v₂ by
    unfold verticalLinePoint; ring] at hZ
  change N*(z.re-u₂)^2/2≤(finiteDysonPhase t y₂ x z).re-
    (finiteDysonPhase t y₂ x (verticalLinePoint u₂ v₂)).re at hZ
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.sub_re]
  nlinarith only [hW,hZ]

end
end AggarwalHuang
