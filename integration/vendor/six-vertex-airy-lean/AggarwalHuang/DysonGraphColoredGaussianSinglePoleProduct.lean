import AggarwalHuang.DysonGraphGaussianSinglePoleProduct

/-! # Independent Gaussian numerator color on the whole-graph single-pole product -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

def dysonGraphColoredGaussianSinglePolePhaseProduct {n : ℕ} (x : Fin n → ℝ)
    (t Egraph Eden b : ℝ) (G : VerticalGraph) (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ)
    (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  let z := positiveCurveExtension Z s p.2
  let Fnum := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Egraph
  let Fden := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Eden
  dysonConjugateIf e (G.velocity p.1)*
    (dysonConjugateIf f ((deriv (finiteDysonPhase t b x) z)⁻¹)*
      (Fnum (dysonConjugateIf e (G.path p.1))/Fden (dysonConjugateIf f z))/
        (dysonConjugateIf e (G.path p.1)-dysonConjugateIf f z))

theorem aestronglyMeasurable_dysonGraphColoredGaussianSinglePolePhaseProduct {n : ℕ}
    (x : Fin n → ℝ) (t Egraph Eden b : ℝ) (G : VerticalGraph)
    (hVel : AEStronglyMeasurable G.velocity volume)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (e f : Bool) (ν : Measure ℝ) [SFinite ν] :
    AEStronglyMeasurable (dysonGraphColoredGaussianSinglePolePhaseProduct x t Egraph Eden b G Z s e f)
      ((volume : Measure ℝ).prod ν) := by
  have hG := G.continuous_path.measurable
  have hZ := measurable_positiveComplexCurveExtension Z s
  have hD := measurable_deriv (finiteDysonPhase t b x)
  have hFn := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Egraph).continuous.measurable
  have hFd := (differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Eden).continuous.measurable
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f).measurable
  have hRest : Measurable (fun p : ℝ×ℝ =>
      dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s p.2))⁻¹)*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Egraph (dysonConjugateIf e (G.path p.1))/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Eden
            (dysonConjugateIf f (positiveCurveExtension Z s p.2)))/
        (dysonConjugateIf e (G.path p.1)-dysonConjugateIf f (positiveCurveExtension Z s p.2))) := by
    have hW := he.comp (hG.comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)))
    have hZp := hZ.comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
    have hZf := hf.comp hZp
    exact ((hf.comp (hD.comp hZp).inv).mul ((hFn.comp hW).div (hFd.comp hZf))).div
      (hW.sub hZf)
  exact ((continuous_dysonConjugateIf e).comp_aestronglyMeasurable hVel.comp_fst).mul hRest.aestronglyMeasurable

theorem dyson_graph_gaussian_mixedColor_singlePole_phase_product_integrable_of_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P B M d : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hb : |dysonGraphEdge t x u v| ≤ P)
    (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ r,0 < (Z r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (Egraph : ℝ) (G : VerticalGraph) (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y)) (hd : 0 < d)
    (hDistance : ∀ r : ℝ,(P^2)⁻¹ < r →∀ y,
      d ≤ ‖G.path y-positiveCurveExtension Z (stieltjesSpectralPoint u v) r‖) :
    let b := dysonGraphEdge t x u v
    let Fnum := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Egraph
    let Fden := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    let μ := (volume : Measure ℝ).prod (volume.restrict (Ioi ((P^2)⁻¹)))
    ∀ e f : Bool,
      Integrable (dysonGraphColoredGaussianSinglePolePhaseProduct x t Egraph b b G Z (stieltjesSpectralPoint u v) e f) μ ∧
      (∫ p,‖dysonGraphColoredGaussianSinglePolePhaseProduct x t Egraph b b G Z (stieltjesSpectralPoint u v) e f p‖ ∂μ) ≤
        (‖Fden (stieltjesSpectralPoint u v)‖⁻¹/d)*
          (∫ y,‖G.velocity y*Fnum (G.path y)‖)*(20000000*P^3*Real.log P) := by
  intro b Fnum Fden μ e f
  let s := stieltjesSpectralPoint u v
  let N := fun y => G.velocity y*Fnum (G.path y)
  let U := fun r : ℝ => Real.exp (-r/2)*
    ‖(deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s r))⁻¹‖
  let C := ‖Fden (stieltjesSpectralPoint u v)‖⁻¹/d
  let ν := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
  have hC : 0 ≤ C := by dsimp only [C];positivity
  have hNI : Integrable N := G.integrable_gaussian_numerator hBound hVel hM _ ht Egraph
  obtain ⟨hUI,hUB⟩ := dyson_steep_inverse_gradient_halfGaussian_cutoff_moment_le_commonCap
    x ht hv hMass k hBand hP hN hT hInv hA hAP hX hb (show |(1:ℝ)|=1 by norm_num) Z hUpper
      (fun r => by simpa only [one_mul] using hPhase r)
  have hMajor : Integrable (fun p : ℝ×ℝ => C*(‖N p.1‖*U p.2)) μ :=
    (hNI.norm.mul_prod hUI).const_mul C
  have hMeas := aestronglyMeasurable_dysonGraphColoredGaussianSinglePolePhaseProduct x t Egraph b b G hVel Z s e f ν
  have hAE : ∀ᵐ p : ℝ×ℝ ∂μ,(P^2)⁻¹ < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi)
  have hDom : ∀ᵐ p : ℝ×ℝ ∂μ,
      ‖dysonGraphColoredGaussianSinglePolePhaseProduct x t Egraph b b G Z s e f p‖ ≤ C*(‖N p.1‖*U p.2) := by
    filter_upwards [hAE] with p hp
    have hP1 : 1 ≤ P := by linarith only [hP]
    have hP0 : 0 < P := by linarith only [hP]
    have hε : 0 < (P^2)⁻¹ := by positivity
    have hr0 : 0 < p.2 := hε.trans hp
    let r : Ioi (0:ℝ) := ⟨p.2,hr0⟩
    have hRecip := dyson_ascent_cross_observation_gaussian_reciprocal_le_halfGaussian
      x ht hv hv hMass hMass hP1 hN hT hInv hA hAP hX hb hb
        (show |dysonGraphEdge t x u v-dysonGraphEdge t x u v| ≤ (10000*P^10)⁻¹ by
          rw [sub_self,abs_zero];positivity) hp.le (hUpper r) (hPhase r) f
    have hSep := G.uniform_signed_pole_distance_of_reflection hReflection (hDistance p.2 hp) e f p.1
    have hPole : ‖(dysonConjugateIf e (G.path p.1)-
        dysonConjugateIf f (positiveCurveExtension Z s p.2))⁻¹‖ ≤ d⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hd hSep
    have hGaussNorm (e' : Bool) (z : ℂ) : ‖Fnum (dysonConjugateIf e' z)‖=‖Fnum z‖ := by
      cases e' <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Fnum,
        gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj]
    have hNorm : ‖dysonGraphColoredGaussianSinglePolePhaseProduct x t Egraph b b G Z s e f p‖=
        ‖N p.1‖*‖(deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s p.2))⁻¹‖*
          ‖(Fden (dysonConjugateIf f (positiveCurveExtension Z s p.2)))⁻¹‖*
            ‖(dysonConjugateIf e (G.path p.1)-dysonConjugateIf f (positiveCurveExtension Z s p.2))⁻¹‖ := by
      dsimp only [dysonGraphColoredGaussianSinglePolePhaseProduct,N]
      simp only [div_eq_mul_inv,norm_mul,norm_dysonConjugateIf]
      rw [hGaussNorm]
      ring
    have hRecip' : ‖(Fden (dysonConjugateIf f (positiveCurveExtension Z s p.2)))⁻¹‖ ≤
        ‖Fden (stieltjesSpectralPoint u v)‖⁻¹*Real.exp (-p.2/2) := by
      simpa only [s,positiveCurveExtension_of_pos Z _ hr0,r] using hRecip
    rw [hNorm]
    have hPair := mul_le_mul hRecip' hPole (norm_nonneg _) (by positivity : 0 ≤ ‖Fden (stieltjesSpectralPoint u v)‖⁻¹*Real.exp (-p.2/2))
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
