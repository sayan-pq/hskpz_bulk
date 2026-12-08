import AggarwalHuang.DysonBandPhaseCriticalEndpoint
import AggarwalHuang.DysonMorseFarGaussianPoleMass

/-! # Uniform far-ascent Gaussian pole mass at any local descent Morse point -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dysonMorse_fixed_local_far_ascent_gaussian_mass {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r p β : ℝ}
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
    (hScale : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹)
    (hβ : 0 ≤ β) (hβUpper : β ≤ 100*(P^2)⁻¹)
    (hLocalPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(β:ℂ))
    (hLocalHeight : Real.sqrt t/8*Real.exp (-4*β) ≤ (G.symm ((p:ℂ)*d)).im)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂)
    let K := fun q : ℝ => Real.exp (-q/2)*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ q))⁻¹‖/
        ‖G.symm ((p:ℂ)*d)-W₀ q‖^2
    IntegrableOn K (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),K q) ≤ 20000000000000*(Real.log P)^3/r := by
  intro W₀ K
  have hP2 : 2 ≤ P := (by norm_num : (2:ℝ)≤100000).trans hP
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hWM : Measurable W₀ := measurable_positiveComplexCurveExtension W _
  have hVM : Measurable (fun q : ℝ =>
      (deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ q))⁻¹) :=
    ((measurable_deriv _).comp hWM).inv
  apply farGaussianPoleSection_integrable_integral_le_log_three hP2 hr _ W₀ _ hWM hVM
  intro q hq
  have hq0 : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans hq
  have hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W₀ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q:ℂ) := by
    rw [show W₀ q=W ⟨q,hq0⟩ from positiveCurveExtension_of_pos W _ hq0]
    exact hWP _
  have hBandHalf := hBand₂.trans (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hPositivePhase (z : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W z)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        (z.val:ℂ)*((1:ℝ):ℂ) := by rw [hWP];push_cast;ring
  have hHeight := dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂ hBandHalf
    (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) W hWU hPositivePhase hWEndpoint ⟨q,hq0⟩
  have hHeight' : Real.sqrt t/8*Real.exp (-4*q) ≤ (W₀ q).im := by
    rw [show W₀ q=W ⟨q,hq0⟩ from positiveCurveExtension_of_pos W _ hq0]
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] : Real.sqrt t/8 ≤ Real.sqrt t/4)
      (Real.exp_nonneg _)).trans hHeight
  exact dysonMorse_near_far_gaussian_inverse_gradient_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d (W₀ q) hdl hdu hr hp hSmall
    hScale hβ hβUpper hq.le (by norm_num : |(-1:ℝ)|=1)
    (by simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hLocalPhase)
    (by simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hPhase)
    hLocalHeight hHeight'


theorem dysonMorse_local_descent_far_ascent_gaussian_mass {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r p κ : ℝ}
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
    (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    :
    let W₀ := positiveCurveExtension W (stieltjesSpectralPoint u₂ v₂)
    let K := fun q : ℝ => Real.exp (-q/2)*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (W₀ q))⁻¹‖/
        ‖G.symm ((p:ℂ)*d)-W₀ q‖^2
    IntegrableOn K (Ioi (100*(P^2)⁻¹)) volume ∧
      (∫ q in Ioi (100*(P^2)⁻¹),K q) ≤ 20000000000000*(Real.log P)^3/r := by
  intro W₀ K
  let β := κ*p^2/2
  have hWEndpoint := dyson_band_affine_phase_lift_saddle_endpoint x ht hv₂ hMass₂ k₂
    (hBand₂.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) 1 W hWU
    (fun q => by simpa only [Complex.ofReal_one,mul_one] using hWP q)
  have hBandHalf := hBand₁
  have hβ : 0 ≤ β := by dsimp only [β];positivity
  have hβUpper : β ≤ 100*(P^2)⁻¹ := by
    have h := local_quadratic_phase_mem_Icc (by positivity : 0 ≤ κ/2) hr.le
      (show (κ/2)*r^2=(P^2)⁻¹ by nlinarith only [hScale]) hp
    dsimp only [β]
    nlinarith only [h.2]
  have hLocalPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.symm ((p:ℂ)*d))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(β:ℂ) := by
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
    rw [norm_div,hDirection,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ,Complex.norm_ofNat]
    nlinarith only [hScale]
  exact dysonMorse_fixed_local_far_ascent_gaussian_mass x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂
    hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d hdl hdu hr hp hSmall hScaleNorm
    hβ hβUpper hLocalPhase hLocalHeight W hWU hWP hWEndpoint

end
end AggarwalHuang
