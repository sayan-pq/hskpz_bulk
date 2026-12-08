import AggarwalHuang.DysonExponentialCrossThreePoleBound
import AggarwalHuang.DysonDescentSheetRealSourceBound
import AggarwalHuang.DysonMixedCutoffRadiusComparison
import AggarwalHuang.DysonMorseSourcePointPolynomialBounds
import AggarwalHuang.DysonDescentGraphPhaseDataAvoidance

/-! # Actual source geometry removes every far-to-tiny-core pole and tilt premise -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 2600000

theorem DysonDescentGraphPhaseData.exponential_core_far_point_geometry
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    {p : ℝ} (hp : |p| ≤ dysonResidueRadialCutoff x u₁ v₁ P/30)
    (l : Bool) (q : Ioi (0:ℝ)) (hq : 100*(P^2)⁻¹ ≤ q.val)
    {z : ℂ} (hz : 0 ≤ z.im)
    (hZFar : 100*(P^2)⁻¹ ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)‖)
    (e f g : Bool) :
    let r := dysonResidueRadialCutoff x u₁ v₁ P
    ‖deriv S p‖ ≤ 2 ∧
      r ≤ ‖dysonConjugateIf e (D.sheet l q)-dysonConjugateIf g (S p)‖ ∧
      r ≤ ‖dysonConjugateIf f z-dysonConjugateIf g (S p)‖ ∧
      ‖Complex.exp ((((dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂)/t:ℝ):ℂ)*
        (dysonConjugateIf g (S p)-dysonConjugateIf e (D.sheet l q)))‖ ≤ 3 := by
  intro r₁
  let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  change ‖dysonSaddleHessian x u₁ v₁‖*r₁^2/2=(P^2)⁻¹ at hScale₁
  change ‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2=(P^2)⁻¹ at hScale₂
  have hκ₁ : 0 < ‖dysonSaddleHessian x u₁ v₁‖ :=
    (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hκ₂ : 0 < ‖dysonSaddleHessian x u₂ v₂‖ :=
    (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  obtain ⟨-,hNear,hRatio,-,-,hSmall₂⟩ := dyson_mixed_intrinsic_cutoff_radii_comparable
    x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hInv hShift hCenters
  change ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₂/100 at hNear
  change r₁ ≤ (4/3:ℝ)*r₂ at hRatio
  change r₂ ≤ v₂/10000 at hSmall₂
  have hSmall : ‖dysonSaddleHessian x u₁ v₁‖*p^2/2 ≤ (P^2)⁻¹ := by
    have hAbs : |p| ≤ r₁ := by linarith only [hp,hr₁]
    have hSq := pow_le_pow_left₀ (abs_nonneg p) hAbs 2
    rw [sq_abs] at hSq
    rw [←hScale₁]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ₁.le) (by norm_num)
  have hCore := norm_dyson_small_radial_ascent_sub_saddle_le_twice_abs x ht hv₁ hMass₁ k₁
    hBand₁ hP S hUpper hPhase hSmall
  have hWFar : 100*(P^2)⁻¹ ≤ ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (D.sheet l q)-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)‖ := by
    rw [D.sheet_phase]
    rw [show finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-
      (q.val:ℂ)-finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)=
        -(q.val:ℂ) by ring]
    simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < q.val from q.prop)] using hq
  have hWGap := dyson_far_phase_distance_from_small_radial_core x ht hv₁ hMass₁ k₁ hBand₁
    hP S hUpper hPhase hp (D.sheet_upper l q).le hWFar e g
  have hZ := dyson_far_phase_distance_from_saddle x ht hv₂ hMass₂ hr₂
    (by linarith only [hSmall₂,hv₂] : 4*r₂ ≤ v₂/400) hScale₂ hZFar
  have hNear' : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ r₂/100 := by
    simpa only [norm_sub_rev] using hNear
  have hCore₂ := norm_sub_le_norm_sub_add_norm_sub (S p) (stieltjesSpectralPoint u₁ v₁)
    (stieltjesSpectralPoint u₂ v₂)
  have hTri := norm_sub_le_norm_sub_add_norm_sub z (S p) (stieltjesSpectralPoint u₂ v₂)
  have hZGap : r₁ ≤ ‖z-S p‖ := by linarith only [hCore₂,hCore,hNear',hTri,hZ,hp,hRatio,hr₂]
  have hNearCore := (norm_dysonMorseCoordinate_of_small_radial_ascent x ht hv₁ hMass₁ k₁
    hBand₁ hP S hUpper hPhase hSmall).2
  have hBall : S p ∈ ball (stieltjesSpectralPoint u₁ v₁) (v₁/400) := by
    rw [mem_ball,dist_eq_norm]
    linarith only [hNearCore,hv₁]
  have hCoreNorm := (dyson_band_morse_source_point_commonCap_bounds x ht hv₁ hMass₁ rfl
    k₁ (hBand₁.trans (by norm_num)) hP1 hN hT hInv ha hBall).1
  have hTilt := norm_exp_dyson_observation_core_tilt_le_three ht hP1 hInv hShift
    (show |(dysonConjugateIf g (S p)).re| ≤ 3*P by
      rw [re_dysonConjugateIf]
      exact (Complex.abs_re_le_norm _).trans hCoreNorm)
    (show |(dysonConjugateIf e (D.sheet l q)).re| ≤ 200*P^5 by
      rw [re_dysonConjugateIf]
      exact D.sheet_real_source_bound k₁ hBand₁ hP1 hN hT hInv hA hAP hX ha l q)
  exact ⟨norm_deriv_dyson_small_radial_ascent_le_two x ht hv₁ hMass₁ k₁ hBand₁ hP S
      hDiff hDeriv hUpper hPhase hSmall,
    by linarith only [hWGap,hr₁],
    hZGap.trans (norm_sub_le_norm_conjugateIf_sub hz (hUpper p).le f g),hTilt⟩

end
end AggarwalHuang
