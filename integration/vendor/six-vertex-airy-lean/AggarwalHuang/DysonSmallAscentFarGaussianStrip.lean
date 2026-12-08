import AggarwalHuang.SmallAscentFarGaussianStripIntegral
import AggarwalHuang.GaussianPoleStripNorm
import AggarwalHuang.DysonSmallAscentFarGaussianRatio
import AggarwalHuang.DysonMorseSmallAscentFarPair
import AggarwalHuang.DysonSameAscentHalfHeightGeometry
import AggarwalHuang.DysonMorseRayRegularityBounds
import AggarwalHuang.DysonBandGlobalSteepHeight
import AggarwalHuang.DysonBandSaddleSensitivity
import AggarwalHuang.DysonSteepPhaseCycle
import AggarwalHuang.DysonCountConjugation

/-! # The actual Gaussian residue correction on a Morse core and an ascent tail -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem dysonMorse_small_ascent_far_gaussian_strip_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r κ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hSrc : G.source=ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hTarget : closedBall 0 (v₁/1600) ⊆ G.target)
    (d : ℂ) (hdLower : (6/7:ℝ) ≤ ‖d‖) (hdUpper : ‖d‖ ≤ 8/7)
    (hr : 0 < r) (hκ : 0 < κ)
    (hDirection : dysonSaddleHessian x u₁ v₁*d^2=(κ:ℂ))
    (hScale : κ*r^2/2=(P^2)⁻¹)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ q,0 < (Z q).im)
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hSub : S ⊆ Icc (-(r/30)) (r/30) ×ˢ Ioi ((P^2)⁻¹))
    (hCore : ∀ p ∈ S,κ*p.1^2/2 ≤ (P^2)⁻¹/1000)
    (τ : ℝ × ℝ → ℂ)
    (hτ : AEStronglyMeasurable τ (((volume : Measure ℝ).prod volume).restrict S))
    (hτBound : ∀ p ∈ S,‖τ p‖ ≤ 1) (e : Bool) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂)
    let f := dysonMorseRay G d
    let Z₀ := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
    let W := fun q => (deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (Z₀ q))⁻¹
    let K := gaussianPoleStripKernel F f (deriv f) Z₀ W τ e
    IntegrableOn K S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S,‖K p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 1000000000000000*(Real.log P)^4 := by
  intro F f Z₀ W K
  let R := r/30
  let β := fun p : ℝ => κ*p^2/2
  let s₂ := stieltjesSpectralPoint u₂ v₂
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hε := inverse_square_phase_cutoff_mem hP1
  have hBand₁Half := hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hBand₂Half := hBand₂.trans (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hScaleNorm : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹ := by
    rw [norm_div,hDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ,Complex.norm_ofNat]
    nlinarith only [hScale]
  have hRadius := dysonMorse_scaled_radius_le_height_div_25600 x ht hv₁ k₁
    (by linarith only [hP] : 100000 ≤ P) hdLower hBand₁Half hScaleNorm
  have hSmall : R ≤ v₁/6400 := by dsimp only [R];linarith only [hRadius,hv₁]
  have hAbs (p : ℝ × ℝ) (hp : p ∈ S) : |p.1| ≤ R := abs_le.mpr (hSub hp).1
  have hBeta (p : ℝ × ℝ) (hp : p ∈ S) : 0 ≤ β p.1 ∧ β p.1 ≤ (P^2)⁻¹/1000 :=
    ⟨by dsimp only [β];positivity,hCore p hp⟩
  have hLocalPhase (p : ℝ × ℝ) (hp : p ∈ S) :
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (f p.1)=
        finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(β p.1:ℂ) := by
    have h := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G hG hSrc hTarget hdUpper hSmall (hAbs p hp)
    rw [hDirection] at h
    change finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (f p.1)-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)=_ at h
    dsimp only [β]
    push_cast at h ⊢
    linear_combination h
  have hFarPhase (q : ℝ) (hq : 0 < q) :
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₀ q)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x s₂+(q:ℂ) := by
    rw [show Z₀ q=Z ⟨q,hq⟩ from positiveCurveExtension_of_pos Z s₂ hq]
    exact hZPhase ⟨q,hq⟩
  have hFarHeight (q : ℝ) (hq : 0 < q) : Real.sqrt t/8*Real.exp (-4*q) ≤ (Z₀ q).im := by
    have hPositivePhase (a : Ioi (0:ℝ)) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z a)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x s₂+(a.val:ℂ)*((1:ℝ):ℂ) := by
      simpa only [Complex.ofReal_one,mul_one] using hZPhase a
    have hHeight := dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂ hBand₂Half
      (Or.inl rfl) Z hZUpper hPositivePhase hZEndpoint ⟨q,hq⟩
    rw [show Z₀ q=Z ⟨q,hq⟩ from positiveCurveExtension_of_pos Z s₂ hq]
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg t] : Real.sqrt t/8 ≤ Real.sqrt t/4)
      (Real.exp_nonneg _)).trans hHeight
  have hLocalHeight (p : ℝ × ℝ) (hp : p ∈ S) :
      Real.sqrt t/8*Real.exp (-4*β p.1) ≤ (f p.1).im := by
    have hHeight := sqrt_time_div_eight_le_im_dysonMorseRay x hv₁ G hG hSrc hTarget hdUpper hSmall
      (hAbs p hp) (sqrt_time_div_four_lt_dyson_band_saddle_height x ht hv₁ hMass₁ k₁ hBand₁Half).le
    have hExp : Real.exp (-4*β p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [(hBeta p hp).1])
    exact ((mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ Real.sqrt t/8)).trans_eq (mul_one _)).trans hHeight
  have hGeom (p : ℝ × ℝ) (hp : p ∈ S) :
      0 < ‖f p.1-Z₀ p.2‖ ∧ 0 < ‖f p.1-star (Z₀ p.2)‖ ∧
      |Real.log (‖f p.1-star (Z₀ p.2)‖/‖f p.1-Z₀ p.2‖)| ≤
        2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(β p.1+p.2) := by
    have hq : 0 < p.2 := hε.1.trans (hSub hp).2
    have hW' : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (f p.1)=
        dysonCriticalPhase x ht (dysonGraphEdge t x u₁ v₁)+(β p.1:ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      exact hLocalPhase p hp
    have hZ' : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₀ p.2)=
        dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)+(p.2:ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      exact hFarPhase p.2 hq
    exact dyson_same_ascent_small_core_far_half_height_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
      hP hN hT hInv hA hAP hX ha hb hShift (hBeta p hp).1 (hBeta p hp).2 (hSub hp).2.le
      hW' hZ' (hLocalHeight p hp) (hFarHeight p.2 hq)
  have hFCont : ContinuousOn f (Icc (-R) R) :=
    continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G hG hSrc hTarget hdUpper hSmall id continuous_id
      (fun _ hp => abs_le.mpr hp)
  let f₀ := (Icc (-R) R).piecewise f (fun _ => (0:ℂ))
  have hF₀ : Measurable f₀ := hFCont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hV : Measurable (deriv f) := measurable_deriv f
  have hZ : Measurable Z₀ := measurable_positiveComplexCurveExtension Z s₂
  have hW : Measurable W := ((measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)).comp hZ).inv
  have hFF : Measurable F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
  let B := fun p : ℝ × ℝ => deriv f p.1 * poleStripReflection e (W p.2) *
    (F (f₀ p.1)/F (poleStripReflection e (Z₀ p.2)))/(f₀ p.1-poleStripReflection e (Z₀ p.2))^2
  have hBM : Measurable B := by
    cases e <;> simp only [B,poleStripReflection,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hKM : AEStronglyMeasurable K (((volume : Measure ℝ).prod volume).restrict S) := by
    apply (hτ.mul hBM.aestronglyMeasurable).congr
    filter_upwards [ae_restrict_mem hS] with p hp
    have hFagree : f₀ p.1=f p.1 := Set.piecewise_eq_of_mem _ _ _ (hSub hp).1
    dsimp only [K,gaussianPoleStripKernel,B]
    simp only [Pi.mul_apply]
    rw [hFagree]
    ring
  apply small_ascent_far_gaussian_strip_integrable_integral_norm_le hP2 hr hS hSub f (deriv f) Z₀ W β hKM
  · intro p hp
    exact ⟨(hBeta p hp).1,by linarith only [(hBeta p hp).2,hε.1]⟩
  · intro p hp
    have hq : 0 < p.2 := hε.1.trans (hSub hp).2
    have hZup : 0 < (Z₀ p.2).im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*p.2)).trans_le (hFarHeight p.2 hq)
    have hPair := dysonMorse_small_ascent_far_pair_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂ hBand₁Half hBand₂
      hP hN hT hInv hA hAP hX ha hb hShift hG hSrc hTarget hr hdLower hdUpper
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hAbs p hp) hScaleNorm
      (hBeta p hp).1 (hBeta p hp).2 (hSub hp).2.le hZup (hLocalPhase p hp) (hFarPhase p.2 hq)
    have hVelocity := dysonMorseRay_real_deriv_eq_complex x ht hv₁ hMass₁ G hG hSrc hTarget hdUpper hSmall (hAbs p hp)
    dsimp only [f,W]
    rw [hVelocity]
    exact hPair
  · intro p hp
    exact (hGeom p hp).2.2
  · intro p hp
    have hq : 0 < p.2 := hε.1.trans (hSub hp).2
    have hWup : 0 < (f p.1).im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*β p.1)).trans_le (hLocalHeight p hp)
    have hZup : 0 < (Z₀ p.2).im := (by positivity : 0 < Real.sqrt t/8*Real.exp (-4*p.2)).trans_le (hFarHeight p.2 hq)
    have hRatio := dyson_small_ascent_far_gaussian_ratio_le x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl k₁
      hBand₁ hP hN hT hInv ha hb hShift (hBeta p hp).1
      (by linarith only [(hBeta p hp).2,hε.1]) hWup hZup (hLocalPhase p hp) (hFarPhase p.2 hq)
    exact norm_gaussianPoleStripKernel_le_weighted_pair F f (deriv f) Z₀ W β τ e p (hτBound p hp)
      (by linarith only [(hBeta p hp).2,hε.2]) hWup hZup
      (sub_ne_zero.mp (norm_pos_iff.mp (hGeom p hp).1))
      (by dsimp only [F];rw [gaussianInverseHeatIntegrand_dyson_conj,norm_conj]) hRatio

end
end AggarwalHuang
