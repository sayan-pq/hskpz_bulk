import AggarwalHuang.VerticalGraphGaussianCoreCauchy

/-! # Absolute colored Gaussian native core products from local Cauchy geometry -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem VerticalGraph.gaussian_singlePole_native_core_integrable_of_local_cauchy
    {n : ℕ} (x : Fin n → ℝ) {t a b B M : ℝ} (ht : 0 < t) (Egraph Eden : ℝ)
    (G : VerticalGraph) (hBound : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (S : ℝ → ℂ) (hS : Continuous S) (hDerivCont : Continuous (deriv S))
    (hUpper : ∀ r ∈ Icc a b,0 < (S r).im)
    {O : Set ℝ} (hO : IsOpen O) (hOB : Bornology.IsBounded O)
    (hCollision : ∀ y : ℝ,∀ r ∈ Icc a b,G.path y=S r → y ∈ O)
    (hLocal : IntegrableOn (fun p : ℝ×ℝ => ‖G.path p.1-S p.2‖⁻¹)
      (O ×ˢ Icc a b) ((volume : Measure ℝ).prod volume)) :
    ∀ e f : Bool,Integrable (dysonGraphColoredGaussianSinglePoleNativeProduct x t Egraph Eden G S e f)
      ((volume : Measure ℝ).prod (volume.restrict (Icc a b))) := by
  let Fnum := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Egraph
  let Fden := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t Eden
  let V := fun y => ‖Fnum (G.path y)‖
  let J := fun p : ℝ×ℝ => V p.1*‖G.path p.1-S p.2‖⁻¹
  let ν := (volume : Measure ℝ).restrict (Icc a b)
  let μ := (volume : Measure ℝ).prod ν
  have hJ0 : IntegrableOn J (univ ×ˢ Icc a b) ((volume : Measure ℝ).prod volume) :=
    G.integrable_gaussian_weighted_core_cauchy x ht Egraph hBound S hS hO hOB hCollision hLocal
  have hMeasure : ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Icc a b)=μ := by
    rw [←Measure.prod_restrict,Measure.restrict_univ]
  have hJI : Integrable J μ := by simpa only [IntegrableOn,hMeasure] using hJ0
  have hImage : (fun y : ℝ => -y) '' (univ : Set ℝ)=univ := by
    exact image_univ_of_surjective neg_surjective
  have hNeg : IntegrableOn (fun p : ℝ×ℝ => J (-p.1,p.2)) (univ ×ˢ Icc a b)
      ((volume : Measure ℝ).prod volume) := by
    have h := (integrableOn_twoParameter_image_iff (fun y : ℝ => -y) id (fun _ => -1) (fun _ => 1)
      (show MeasurableSet (univ : Set ℝ) from MeasurableSet.univ) measurableSet_Icc
      (fun y _ => hasDerivAt_neg y) (fun y _ => hasDerivAt_id y)
      neg_injective.injOn (injOn_id _) J).mp (by simpa only [hImage,image_id] using hJ0)
    simpa only [twoParameterMap,Prod.map_def,id_eq,neg_mul,mul_one,abs_neg,abs_one,one_smul] using h
  have hNegI : Integrable (fun p : ℝ×ℝ => J (-p.1,p.2)) μ := by
    simpa only [IntegrableOn,hMeasure] using hNeg
  have hNumC : Continuous Fnum := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hDenC : Continuous Fden := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hDenNZ (r : ℝ) (hr : r ∈ Icc a b) : Fden (S r) ≠ 0 :=
    gaussianInverseHeatIntegrand_ne_zero_of_not_start x t Eden (S r) (fun i he => by
      have hi := congrArg Complex.im he
      simp only [Complex.ofReal_im] at hi
      exact (hUpper r hr).ne' hi)
  have hOuterC : ContinuousOn (fun r => deriv S r/Fden (S r)) (Icc a b) :=
    hDerivCont.continuousOn.div (hDenC.comp hS).continuousOn hDenNZ
  obtain ⟨L₀,hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hOuterC
  let L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  have hOuter (r : ℝ) (hr : r ∈ Icc a b) : ‖deriv S r/Fden (S r)‖ ≤ L :=
    (hL₀ r hr).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := (norm_nonneg (G.velocity 0)).trans (hM 0)
  have hGaussNorm (E : ℝ) (e : Bool) (z : ℂ) :
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (dysonConjugateIf e z)‖=
        ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z‖ := by
    cases e <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
      gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj]
  have hVSym (y : ℝ) : V (-y)=V y := by
    dsimp only [V,Fnum]
    rw [hReflection,gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj]
  intro e f
  have hGPathM := G.continuous_path.measurable
  have hSM := hS.measurable
  have hDM := hDerivCont.measurable
  have hFnM := hNumC.measurable
  have hFdM := hDenC.measurable
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f).measurable
  have hRest : Measurable (fun p : ℝ×ℝ =>
      dysonConjugateIf f (deriv S p.2)*(Fnum (dysonConjugateIf e (G.path p.1))/Fden (dysonConjugateIf f (S p.2)))/
        (dysonConjugateIf e (G.path p.1)-dysonConjugateIf f (S p.2))) := by fun_prop
  have hKM : AEStronglyMeasurable (dysonGraphColoredGaussianSinglePoleNativeProduct x t Egraph Eden G S e f) μ :=
    ((continuous_dysonConjugateIf e).comp_aestronglyMeasurable hVel.comp_fst).mul hRest.aestronglyMeasurable
  have hPole (y r : ℝ) :
      ‖(dysonConjugateIf e (G.path y)-dysonConjugateIf f (S r))⁻¹‖ ≤
        ‖G.path y-S r‖⁻¹+‖G.path (-y)-S r‖⁻¹ := by
    have h0 : 0 ≤ ‖G.path y-S r‖⁻¹ := by positivity
    have h1 : 0 ≤ ‖G.path (-y)-S r‖⁻¹ := by positivity
    cases e <;> cases f
    · change ‖(G.path y-S r)⁻¹‖ ≤ _
      rw [norm_inv]
      exact le_add_of_nonneg_right h1
    · change ‖(G.path y-conj (S r))⁻¹‖ ≤ _
      rw [←Complex.norm_conj ((G.path y-conj (S r))⁻¹),map_inv₀,map_sub,Complex.conj_conj,←hReflection y,norm_inv]
      exact le_add_of_nonneg_left h0
    · change ‖(conj (G.path y)-S r)⁻¹‖ ≤ _
      rw [←hReflection y,norm_inv]
      exact le_add_of_nonneg_left h0
    · change ‖(conj (G.path y)-conj (S r))⁻¹‖ ≤ _
      rw [←map_sub,←map_inv₀,Complex.norm_conj,norm_inv]
      exact le_add_of_nonneg_right h1
  have hNorm (p : ℝ×ℝ) :
      ‖dysonGraphColoredGaussianSinglePoleNativeProduct x t Egraph Eden G S e f p‖=
        ‖G.velocity p.1‖*‖deriv S p.2/Fden (S p.2)‖*V p.1*
          ‖(dysonConjugateIf e (G.path p.1)-dysonConjugateIf f (S p.2))⁻¹‖ := by
    dsimp only [dysonGraphColoredGaussianSinglePoleNativeProduct,V]
    simp only [norm_mul,norm_div,norm_dysonConjugateIf,norm_inv]
    rw [hGaussNorm Egraph,hGaussNorm Eden]
    dsimp only [Fnum,Fden]
    ring
  have hMajor : Integrable (fun p : ℝ×ℝ => (M*L)*(J p+J (-p.1,p.2))) μ :=
    (hJI.add hNegI).const_mul (M*L)
  have hAE : ∀ᵐ p : ℝ×ℝ ∂μ,p.2 ∈ Icc a b :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Icc)
  apply hMajor.mono' hKM
  filter_upwards [hAE] with p hp
  rw [hNorm]
  have hCoeff := mul_le_mul (hM p.1) (hOuter p.2 hp) (norm_nonneg _) hM0
  have hCoeffV := mul_le_mul_of_nonneg_right hCoeff (norm_nonneg (Fnum (G.path p.1)))
  have hFirst := mul_le_mul_of_nonneg_right hCoeffV (norm_nonneg
    ((dysonConjugateIf e (G.path p.1)-dysonConjugateIf f (S p.2))⁻¹))
  have hSecond := mul_le_mul_of_nonneg_left (hPole p.1 p.2)
    (mul_nonneg (mul_nonneg hM0 hL) (norm_nonneg (Fnum (G.path p.1))))
  exact hFirst.trans (hSecond.trans_eq (by dsimp only [J];rw [hVSym];ring))

end
end AggarwalHuang
