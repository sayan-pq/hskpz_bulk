import AggarwalHuang.DysonMorseFarGaussianPoleMass

/-! # Source-controlled point domination for a local ascent and a far descent -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem dysonMorse_local_ascent_far_descent_gaussian_point {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r p κ q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/2)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 100000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hdl : (6/7:ℝ) ≤ ‖d‖) (hdu : ‖d‖ ≤ (8/7:ℝ)) (hr : 0 < r) (hp : |p| ≤ 10*r)
    (hSmall : 10*r ≤ v₁/6400)
    (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u₁ v₁*d^2=(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹)
    (z : ℂ) (hFar : 100*(P^2)⁻¹ ≤ q)
    (hFarPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q:ℂ))
    (hFarHeight : Real.sqrt t/8*Real.exp (-4*q) ≤ z.im) :
    0 < ‖G.symm ((p:ℂ)*d)-z‖ ∧
      Real.exp (-q/2)*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z)⁻¹‖/
        ‖G.symm ((p:ℂ)*d)-z‖^2 ≤
      (3200000000*(Real.log P)^2/r)*halfExponentialQuarticPoleWeight q := by
  let β := κ*p^2/2
  have hBandHalf := hBand₁
  have hβ : 0 ≤ β := by dsimp only [β];positivity
  have hβUpper : β ≤ 100*(P^2)⁻¹ := by
    have h := local_quadratic_phase_mem_Icc (by positivity : 0 ≤ κ/2) hr.le
      (show (κ/2)*r^2=(P^2)⁻¹ by nlinarith only [hScale]) hp
    dsimp only [β]
    nlinarith only [h.2]
  have hLocalPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(β:ℂ) := by
    have h := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G hG hSrc hTarget hdu hSmall hp
    rw [hDirection] at h
    change finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)=_ at h
    dsimp only [β]
    push_cast at h ⊢
    linear_combination h
  have hLocalHeight : Real.sqrt t/8*Real.exp (-4*β) ≤ (G.symm ((p:ℂ)*d)).im := by
    have hHeight := sqrt_time_div_eight_le_im_dysonMorseRay x hv₁ G hG hSrc hTarget hdu hSmall hp
      (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₁ hMass₁ k₁ hBandHalf).le
    have hExp : Real.exp (-4*β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hβ])
    exact ((mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ Real.sqrt t/8)).trans_eq (mul_one _)).trans hHeight
  have hScaleNorm : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹ := by
    rw [norm_div,hDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ,Complex.norm_ofNat]
    nlinarith only [hScale]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hq : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hFar
  have hCut : (P^2)⁻¹ ≤ β+q := by linarith only [hε,hFar,hβ]
  have hLocalPhase' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+(β:ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
  have hFarPhase' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)-(q:ℂ) := by
    rwa [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
  have hPos := (dyson_mixed_steep_commonCap_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
    hP1 hN hT hInv hA hAP hX ha hb hShift hβ hq.le hCut (by norm_num : |(1:ℝ)|=1)
    (by simpa only [one_mul] using hLocalPhase') (by simpa only [one_mul] using hFarPhase')
    hLocalHeight hFarHeight).1
  refine ⟨hPos,?_⟩
  exact dysonMorse_near_far_gaussian_inverse_gradient_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d z hdl hdu hr hp hSmall hScaleNorm
    hβ hβUpper hFar (by norm_num : |(1:ℝ)|=1)
    (by simpa only [one_mul] using hLocalPhase) (by simpa only [one_mul] using hFarPhase)
    hLocalHeight hFarHeight

end
end AggarwalHuang
