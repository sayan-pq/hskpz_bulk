import AggarwalHuang.VerticalGraphUniformPoleDistance
import AggarwalHuang.GaussianGraphCauchyBounds
import AggarwalHuang.DysonMixedSteepGaussianRatio
import AggarwalHuang.DysonSinglePhaseInverseGradientMoment

/-! # Absolute whole-graph Gaussian single-pole products with a far ascent -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

def dysonGraphGaussianSinglePolePhaseProduct {n : ℕ} (x : Fin n → ℝ)
    (t a b : ℝ) (G : VerticalGraph) (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ)
    (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  let z := positiveCurveExtension Z s p.2
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  dysonConjugateIf e (G.velocity p.1)*
    (dysonConjugateIf f ((deriv (finiteDysonPhase t b x) z)⁻¹)*
      (F (dysonConjugateIf e (G.path p.1))/F (dysonConjugateIf f z))/
        (dysonConjugateIf e (G.path p.1)-dysonConjugateIf f z))

theorem aestronglyMeasurable_dysonGraphGaussianSinglePolePhaseProduct {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (G : VerticalGraph)
    (hVel : AEStronglyMeasurable G.velocity volume)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (e f : Bool) (ν : Measure ℝ) [SFinite ν] :
    AEStronglyMeasurable (dysonGraphGaussianSinglePolePhaseProduct x t a b G Z s e f)
      ((volume : Measure ℝ).prod ν) := by
  have hG := G.continuous_path.measurable
  have hZ := measurable_positiveComplexCurveExtension Z s
  have hD := measurable_deriv (finiteDysonPhase t b x)
  have hF := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a).continuous.measurable
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f).measurable
  have hRest : Measurable (fun p : ℝ×ℝ =>
      dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s p.2))⁻¹)*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf e (G.path p.1))/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
            (dysonConjugateIf f (positiveCurveExtension Z s p.2)))/
        (dysonConjugateIf e (G.path p.1)-dysonConjugateIf f (positiveCurveExtension Z s p.2))) := by
    fun_prop
  exact ((continuous_dysonConjugateIf e).comp_aestronglyMeasurable hVel.comp_fst).mul hRest.aestronglyMeasurable

theorem dyson_ascent_cross_observation_gaussian_reciprocal_le_halfGaussian {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hr : (P^2)⁻¹ ≤ r) {z : ℂ} (hz : 0 < z.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r:ℂ))
    (f : Bool) :
    let a := dysonGraphEdge t x u₁ v₁
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    ‖(F (dysonConjugateIf f z))⁻¹‖ ≤
      ‖F (stieltjesSpectralPoint u₁ v₁)‖⁻¹*Real.exp (-r/2) := by
  intro a F
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hr0 : 0 ≤ r := (by positivity : 0 < (P^2)⁻¹).le.trans hr
  have hs : 0 < (stieltjesSpectralPoint u₁ v₁).im := by simpa only [stieltjesSpectralPoint_im] using hv₁
  have hW : finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)=dysonCriticalPhase x ht a-(0:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl,sub_zero]
  have hZ : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z=
      dysonCriticalPhase x ht (dysonGraphEdge t x u₂ v₂)+(r:ℂ) := by
    rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
    exact hPhase
  have hRatio := (dyson_mixed_steep_commonCap_reflected_gaussian_ratio_decay x ht hv₁ hv₂ hMass₁ hMass₂
    rfl rfl hP hN hT hInv hA hAP hX ha hb hShift (le_refl 0) hr0
      (by simpa only [zero_add] using hr) hs hz hW hZ false f).1
  have hNorm : 0 < ‖F (stieltjesSpectralPoint u₁ v₁)‖ := by
    rw [norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t a hs]
    exact Real.exp_pos _
  have h := mul_le_mul_of_nonneg_left hRatio (inv_nonneg.mpr hNorm.le)
  change ‖F (stieltjesSpectralPoint u₁ v₁)‖⁻¹*
    ‖F (stieltjesSpectralPoint u₁ v₁)/F (dysonConjugateIf f z)‖ ≤ _ at h
  rw [div_eq_mul_inv,norm_mul,←mul_assoc,inv_mul_cancel₀ hNorm.ne',one_mul] at h
  simpa only [zero_add] using h

theorem dyson_graph_gaussian_singlePole_phase_product_integrable_of_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P B M d : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₂ : ℕ)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ r,0 < (Z r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (G : VerticalGraph) (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y)) (hd : 0 < d)
    (hDistance : ∀ r : ℝ,(P^2)⁻¹ < r →∀ y,
      d ≤ ‖G.path y-positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂) r‖) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
    let μ := (volume : Measure ℝ).prod (volume.restrict (Ioi ((P^2)⁻¹)))
    ∀ e f : Bool,
      Integrable (dysonGraphGaussianSinglePolePhaseProduct x t a b G Z (stieltjesSpectralPoint u₂ v₂) e f) μ ∧
      (∫ p,‖dysonGraphGaussianSinglePolePhaseProduct x t a b G Z (stieltjesSpectralPoint u₂ v₂) e f p‖ ∂μ) ≤
        (‖F (stieltjesSpectralPoint u₁ v₁)‖⁻¹/d)*
          (∫ y,‖G.velocity y*F (G.path y)‖)*(20000000*P^3*Real.log P) := by
  intro a b F μ e f
  let s := stieltjesSpectralPoint u₂ v₂
  let N := fun y => G.velocity y*F (G.path y)
  let U := fun r : ℝ => Real.exp (-r/2)*
    ‖(deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s r))⁻¹‖
  let C := ‖F (stieltjesSpectralPoint u₁ v₁)‖⁻¹/d
  let ν := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
  have hC : 0 ≤ C := by dsimp only [C];positivity
  have hNI : Integrable N := G.integrable_gaussian_numerator hBound hVel hM _ ht a
  obtain ⟨hUI,hUB⟩ := dyson_steep_inverse_gradient_halfGaussian_cutoff_moment_le_commonCap
    x ht hv₂ hMass₂ k₂ hBand₂ hP hN hT hInv hA hAP hX hb (show |(1:ℝ)|=1 by norm_num) Z hUpper
      (fun r => by simpa only [one_mul] using hPhase r)
  have hMajor : Integrable (fun p : ℝ×ℝ => C*(‖N p.1‖*U p.2)) μ :=
    (hNI.norm.mul_prod hUI).const_mul C
  have hMeas := aestronglyMeasurable_dysonGraphGaussianSinglePolePhaseProduct x t a b G hVel Z s e f ν
  have hAE : ∀ᵐ p : ℝ×ℝ ∂μ,(P^2)⁻¹ < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi)
  have hDom : ∀ᵐ p : ℝ×ℝ ∂μ,
      ‖dysonGraphGaussianSinglePolePhaseProduct x t a b G Z s e f p‖ ≤ C*(‖N p.1‖*U p.2) := by
    filter_upwards [hAE] with p hp
    have hP1 : 1 ≤ P := by linarith only [hP]
    have hP0 : 0 < P := by linarith only [hP]
    have hε : 0 < (P^2)⁻¹ := by positivity
    have hr0 : 0 < p.2 := hε.trans hp
    let r : Ioi (0:ℝ) := ⟨p.2,hr0⟩
    have hRecip := dyson_ascent_cross_observation_gaussian_reciprocal_le_halfGaussian
      x ht hv₁ hv₂ hMass₁ hMass₂ hP1 hN hT hInv hA hAP hX ha hb hShift hp.le
        (hUpper r) (hPhase r) f
    have hSep := G.uniform_signed_pole_distance_of_reflection hReflection (hDistance p.2 hp) e f p.1
    have hPole : ‖(dysonConjugateIf e (G.path p.1)-
        dysonConjugateIf f (positiveCurveExtension Z s p.2))⁻¹‖ ≤ d⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hd hSep
    have hGaussNorm (e' : Bool) (z : ℂ) : ‖F (dysonConjugateIf e' z)‖=‖F z‖ := by
      cases e' <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,F,
        gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj]
    have hNorm : ‖dysonGraphGaussianSinglePolePhaseProduct x t a b G Z s e f p‖=
        ‖N p.1‖*‖(deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s p.2))⁻¹‖*
          ‖(F (dysonConjugateIf f (positiveCurveExtension Z s p.2)))⁻¹‖*
            ‖(dysonConjugateIf e (G.path p.1)-dysonConjugateIf f (positiveCurveExtension Z s p.2))⁻¹‖ := by
      dsimp only [dysonGraphGaussianSinglePolePhaseProduct,N]
      simp only [div_eq_mul_inv,norm_mul,norm_dysonConjugateIf]
      rw [hGaussNorm]
      ring
    have hRecip' : ‖(F (dysonConjugateIf f (positiveCurveExtension Z s p.2)))⁻¹‖ ≤
        ‖F (stieltjesSpectralPoint u₁ v₁)‖⁻¹*Real.exp (-p.2/2) := by
      simpa only [s,positiveCurveExtension_of_pos Z _ hr0,r] using hRecip
    rw [hNorm]
    have hPair := mul_le_mul hRecip' hPole (norm_nonneg _) (by positivity : 0 ≤ ‖F (stieltjesSpectralPoint u₁ v₁)‖⁻¹*Real.exp (-p.2/2))
    have h := mul_le_mul_of_nonneg_left hPair (mul_nonneg (norm_nonneg (N p.1))
      (norm_nonneg ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s p.2))⁻¹)))
    convert h using 1 <;> (try dsimp only [C,U]) <;> ring
  have hI := hMajor.mono' hMeas hDom
  have hCmp := integral_mono_ae hI.norm hMajor hDom
  rw [integral_const_mul] at hCmp
  have hProd : (∫ p : ℝ×ℝ,‖N p.1‖*U p.2 ∂μ)=
      (∫ y,‖N y‖)*(∫ r,U r ∂ν) :=
    integral_prod_mul (μ:=(volume : Measure ℝ)) (ν:=ν) (fun y => ‖N y‖) U
  rw [hProd] at hCmp
  have hN0 : 0 ≤ ∫ y,‖N y‖ ∂(volume : Measure ℝ) :=
    integral_nonneg (fun y => norm_nonneg (N y))
  have hScale := mul_le_mul_of_nonneg_left hUB
    (mul_nonneg hC hN0)
  refine ⟨hI,hCmp.trans ?_⟩
  convert hScale using 1
  dsimp only [C,N,U]
  ring

end
end AggarwalHuang
