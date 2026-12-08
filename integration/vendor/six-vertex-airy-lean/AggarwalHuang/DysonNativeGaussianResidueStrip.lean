import AggarwalHuang.DysonSmallAscentFarGaussianStrip
import AggarwalHuang.DysonRadialMorseArmTransfer
import AggarwalHuang.DysonPositiveRadialProductTransfer
import AggarwalHuang.DysonResidueRadialCutoff
import AggarwalHuang.DysonSteepDirectionComponents
import AggarwalHuang.SecondQuadraticPullback
import AggarwalHuang.QuadraticTinyCoreLocality
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # The Gaussian residue-strip bound on the genuine positive radial contours -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

def tinyCoreFarRadialSet (H₁ H₂ P : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ H₁*p.1^2/2 ≤ (P^2)⁻¹/1000 ∧ (P^2)⁻¹ < H₂*p.2^2/2}

theorem dyson_positive_radial_gaussian_residue_strip_integrable_log_four {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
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
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (τ : ℂ → ℂ) (hτ : Measurable τ) (hτBound : ∀ z,‖τ z‖ ≤ 1) (e : Bool) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂)
    let K := gaussianPoleStripKernel F S₁ (deriv S₁) S₂ (deriv S₂) (fun p => τ (S₁ p.1)) e
    let D := tinyCoreFarRadialSet ‖dysonSaddleHessian x u₁ v₁‖ ‖dysonSaddleHessian x u₂ v₂‖ P
    IntegrableOn K D ((volume : Measure ℝ).prod volume) ∧
      (∫ p in D,‖K p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 1000000000000000*(Real.log P)^4 := by
  intro F K D
  let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let r := dysonResidueRadialCutoff x u₁ v₁ P
  have hH₁ : 0 < H₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₂ : 0 < H₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hEps := inverse_square_phase_cutoff_mem hP1
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < r at hr
  change H₁*r^2/2=(P^2)⁻¹ at hScale
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₁ hMass₁
  obtain ⟨_,d,-,hd,-,hAsc,-,-,-⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u₁ v₁) (dysonSaddleHessian_re_pos x u₁ hv₁)
  have hDirection : dysonSaddleHessian x u₁ v₁*d^2=(H₁:ℂ) := by simpa only [one_mul] using hAsc
  have hdLower : (6/7:ℝ) ≤ ‖d‖ := by rw [hd];norm_num
  have hdUpper : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hScaleNorm : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r^2=(P^2)⁻¹ := by
    rw [norm_div,hDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH₁,Complex.norm_ofNat]
    nlinarith only [hScale]
  have hBandHalf := hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hRadius := dysonMorse_scaled_radius_le_height_div_25600 x ht hv₁ k₁
    (by linarith only [hP] : 100000 ≤ P) hdLower hBandHalf hScaleNorm
  have hSmall : r ≤ v₁/6400 := by linarith only [hRadius,hv₁]
  obtain ⟨ε,hε,hArmRaw⟩ := exists_dyson_band_radial_arm_morse_coordinate x ht hv₁ hMass₁ k₁
    (hBand₁.trans_lt (by norm_num)) hG hSrc hTarget hH₁ hDirection hdUpper hr.le hSmall
    hEps.1 hScale.ge (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) S₁ hDiff₁.continuous hUpper₁ hPhase₁
  let f := dysonMorseRay G d
  have hεAbs : |ε|=1 := by rcases hε with h|h <;> rw [h] <;> norm_num
  have hεNe : ε ≠ 0 := by intro hz;rw [hz,abs_zero] at hεAbs;norm_num at hεAbs
  have hArm (p : ℝ) (hp : 0 < p) (hSmallP : H₁*p^2/2 ≤ (P^2)⁻¹) : S₁ p=f (ε*p) := by
    simpa only [one_mul,hd,div_one] using hArmRaw p hp hSmallP
  let Z := dysonRadialPhaseBranch S₂ hDiff₂.continuous H₂
  have hZ := dysonRadialPhaseBranch_properties x hv₂ S₂ hDiff₂.continuous hUpper₂ hPhase₂
  have hZEnd : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂)) := by
    rw [←hZero₂]
    exact dysonRadialPhaseBranch_endpoint S₂ hDiff₂.continuous H₂
  let Z₀ := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
  let W := fun q => (deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (Z₀ q))⁻¹
  let T : Set (ℝ × ℝ) := (Icc (-(r/30)) (r/30) ×ˢ Ioi ((P^2)⁻¹)) ∩
    {p | H₁*p.1^2/2 ≤ (P^2)⁻¹/1000}
  have hTSet : MeasurableSet T := by
    apply (measurableSet_Icc.prod measurableSet_Ioi).inter
    exact measurableSet_le (by fun_prop) measurable_const
  have hD : MeasurableSet D := by
    change MeasurableSet
      ({p : ℝ × ℝ | 0 < p.1} ∩ ({p | 0 < p.2} ∩
        ({p | H₁ * p.1^2/2 ≤ (P^2)⁻¹/1000} ∩ {p | (P^2)⁻¹ < H₂ * p.2^2/2})))
    have hA : Measurable (fun p : ℝ × ℝ => H₁*p.1^2/2) := by fun_prop
    have hB : Measurable (fun p : ℝ × ℝ => H₂*p.2^2/2) := by fun_prop
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_le hA measurable_const).inter
          (measurableSet_lt measurable_const hB)))
  let τ₀ := fun p : ℝ × ℝ => τ (f p.1)
  have hFCont : ContinuousOn f (Icc (-(r/30)) (r/30)) :=
    continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G hG hSrc hTarget hdUpper
      (by linarith only [hSmall,hr,hv₁] : r/30 ≤ v₁/6400) id continuous_id (fun _ hp => abs_le.mpr hp)
  let f₀ := (Icc (-(r/30)) (r/30)).piecewise f (fun _ => (0:ℂ))
  have hF₀ : Measurable f₀ := hFCont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hτ₀ : AEStronglyMeasurable τ₀ (((volume : Measure ℝ).prod volume).restrict T) := by
    apply (hτ.comp (hF₀.comp measurable_fst)).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem hTSet] with p hp
    change τ (f₀ p.1)=τ (f p.1)
    rw [show f₀ p.1=f p.1 from Set.piecewise_eq_of_mem _ _ _ hp.1.1]
  let L := gaussianPoleStripKernel F f (deriv f) Z₀ W τ₀ e
  have hLI := dysonMorse_small_ascent_far_gaussian_strip_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget
    d hdLower hdUpper hr hH₁ hDirection hScale Z hZ.1 hZ.2 hZEnd hTSet (fun _ hp => hp.1)
    (fun _ hp => hp.2) τ₀ hτ₀ (fun p _ => hτBound _) e
  have hMaps : MapsTo (fun p : ℝ × ℝ => (ε*p.1,dysonRadialPhaseParameter H₂ p.2)) D T := by
    intro p hp
    have hp' : 0 < p.1 ∧ 0 < p.2 ∧ H₁*p.1^2/2 ≤ (P^2)⁻¹/1000 ∧ (P^2)⁻¹ < H₂*p.2^2/2 := hp
    have hLocal := abs_le_thirtieth_of_quadratic_phase_cutoff hH₁ hr hScale hp'.2.2.1
    have hAbs : |ε*p.1| ≤ r/30 := by rw [abs_mul,hεAbs,one_mul];exact hLocal
    have hSq : (ε*p.1)^2=p.1^2 := by rcases hε with h|h <;> rw [h] <;> ring
    exact ⟨⟨abs_le.mp hAbs,hp'.2.2.2⟩,by
      change H₁*(ε*p.1)^2/2 ≤ _
      rw [hSq]
      exact hp'.2.2.1⟩
  have hPull := linear_first_second_quadratic_pullback_integrable_norm_le hεNe hH₂ hD
    (fun p hp => hp.2.1) L hLI.1 hLI.2 hMaps
  have hNorm (p : ℝ × ℝ) (hp : p ∈ D) :
      ‖K p‖=‖|ε*(H₂*p.2)| • L (ε*p.1,dysonRadialPhaseParameter H₂ p.2)‖ := by
    have hp' : 0 < p.1 ∧ 0 < p.2 ∧ H₁*p.1^2/2 ≤ (P^2)⁻¹/1000 ∧ (P^2)⁻¹ < H₂*p.2^2/2 := hp
    have hLocal : H₁*p.1^2/2 < (P^2)⁻¹ := by linarith only [hp'.2.2.1,hEps.1]
    have hAt₁ := hArm p.1 hp'.1 hLocal.le
    have hGerm := eventuallyEq_of_quadratic_phase_core hArm hp'.1 hLocal
    have hDer₁ : ‖deriv S₁ p.1‖=‖deriv f (ε*p.1)‖ := by
      rcases hε with h|h
      · rw [h] at hGerm ⊢
        simp only [one_mul] at hGerm ⊢
        rw [hGerm.deriv_eq]
      · rw [h] at hGerm ⊢
        simp only [neg_one_mul] at hGerm ⊢
        rw [hGerm.deriv_eq,deriv_comp_neg,norm_neg]
    have hQ := dysonRadialPhaseParameter_pos hH₂ hp'.2.1.ne'
    have hAt₂ : Z₀ (dysonRadialPhaseParameter H₂ p.2)=S₂ p.2 := by
      change positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) (dysonRadialPhaseParameter H₂ p.2)=_
      rw [positiveCurveExtension_of_pos Z _ hQ]
      exact dysonRadialPhaseBranch_at_quadratic S₂ hDiff₂.continuous hH₂ hp'.2.1
    have hDer₂ := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv₂ hMass₂
      S₂ hDiff₂ hUpper₂ hPhase₂ hp'.2.1
    have hVel₂ : ‖deriv S₂ p.2‖=(H₂*p.2)*‖W (dysonRadialPhaseParameter H₂ p.2)‖ := by
      rw [hDer₂,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hH₂ hp'.2.1)]
      rw [show W (dysonRadialPhaseParameter H₂ p.2)=
        (deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (S₂ p.2))⁻¹ by
          dsimp only [W];rw [hAt₂]]
    have hJ : |ε*(H₂*p.2)|=H₂*p.2 := by
      rw [abs_mul,hεAbs,one_mul,abs_of_pos (mul_pos hH₂ hp'.2.1)]
    have hRef (z : ℂ) : ‖poleStripReflection e z‖=‖z‖ := by cases e <;> simp [poleStripReflection]
    dsimp only [K,L,gaussianPoleStripKernel,τ₀]
    simp only [norm_smul,Real.norm_eq_abs,abs_abs,norm_div,norm_mul,norm_pow,hRef]
    rw [hAt₁,hAt₂,hDer₁,hVel₂,hJ]
    ring
  have hS₁ : Measurable S₁ := hDiff₁.continuous.measurable
  have hS₂ : Measurable S₂ := hDiff₂.continuous.measurable
  have hFK : Measurable F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
  have hV₁ : Measurable (deriv S₁) := measurable_deriv S₁
  have hV₂ : Measurable (deriv S₂) := measurable_deriv S₂
  have hKM : Measurable K := by
    change Measurable (fun p : ℝ × ℝ => τ (S₁ p.1)*deriv S₁ p.1*poleStripReflection e (deriv S₂ p.2)*
      (F (S₁ p.1)/F (poleStripReflection e (S₂ p.2)))/(S₁ p.1-poleStripReflection e (S₂ p.2))^2)
    cases e <;> simp only [poleStripReflection,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hNormAE : (fun p => ‖K p‖) =ᵐ[((volume : Measure ℝ).prod volume).restrict D]
      (fun p => ‖|ε*(H₂*p.2)| • L (ε*p.1,dysonRadialPhaseParameter H₂ p.2)‖) :=
    (ae_restrict_mem hD).mono hNorm
  have hKI : IntegrableOn K D ((volume : Measure ℝ).prod volume) :=
    hPull.1.norm.mono' hKM.aestronglyMeasurable (hNormAE.mono fun p hp => hp.le)
  exact ⟨hKI,(integral_congr_ae hNormAE).trans_le hPull.2⟩

end
end AggarwalHuang
