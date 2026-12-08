import AggarwalHuang.DysonFarLeftSecondCapCrossAlgebra
import AggarwalHuang.DysonGraphColoredGaussianSinglePoleNativeProduct
import AggarwalHuang.DysonCombinedCrossMeasurable

/-! # The real-gap remainder of the original combined left closing cap -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000

def dysonCombinedSecondVerticalCapKernel {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL U : ℝ) (S : ℝ → ℂ)
    (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  dysonConjugateIf e I*dysonConjugateIf f (deriv S p.2)*
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL
      (dysonConjugateIf f (S p.2)) (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I))

theorem integral_norm_dysonGraphColoredGaussianSinglePoleNativeProduct {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (G : VerticalGraph) (S : ℝ → ℂ)
    (f : Bool) (r : ℝ) :
    (∫ y,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a b G S false f (y,r)‖)=
      ‖deriv S r‖*‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
        (dysonConjugateIf f (S r)))⁻¹‖*
          gaussianGraphSinglePoleAbsoluteMass G (dysonStartingPolynomial x) t a (dysonConjugateIf f (S r)) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
  let Fden := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
  have hPoint (y : ℝ) : ‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a b G S false f (y,r)‖=
      (‖deriv S r‖*‖(Fden (dysonConjugateIf f (S r)))⁻¹‖)*
        ‖G.velocity y*(F (G.path y)/(G.path y-dysonConjugateIf f (S r)))‖ := by
    cases f <;> simp only [dysonGraphColoredGaussianSinglePoleNativeProduct,dysonConjugateIf,
      Bool.false_eq_true,if_false,if_true,norm_mul,norm_div,norm_inv,Complex.norm_conj]
    all_goals dsimp only [F,Fden];ring
  simp_rw [hPoint]
  rw [integral_const_mul]
  rfl

theorem dyson_combined_far_left_second_cap_native_integrable_bound {n : ℕ}
    (x : Fin n → ℝ) {t a b L d h Q : ℝ} (ht : 0 < t) (hab : b ≤ a)
    (hL : 0 < L) (hd : 0 < d) (hh : 0 ≤ h)
    (GA GB : VerticalGraph) {BA MA BB MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA)
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB)
    (cR cL U : ℝ) (S : ℝ → ℂ) (hS : Differentiable ℝ S)
    (J : Set ℝ) (hJ : MeasurableSet J) (e f : Bool)
    (hSingle : Integrable (dysonGraphColoredGaussianSinglePoleNativeProduct x t a b GA S false f)
      ((volume : Measure ℝ).prod (volume.restrict J)))
    (hSpeed : IntegrableOn (fun r => ‖deriv S r‖) J)
    (hCapNonpos : U ≤ 0)
    (hGeom : ∀ y ∈ Icc 0 h,∀ r ∈ J,
      let cap := dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)
      let z := dysonConjugateIf f (S r)
      (∀ i,cap ≠ (x i:ℂ)) ∧ (∀ i,z ≠ (x i:ℂ)) ∧
      cap.re ≤ (GA.path cap.im).re ∧ cap.re ≤ (GB.path cap.im).re ∧
      cap.re < cR ∧ z.re < cR ∧ cL < cap.re ∧ cL < z.re ∧
      BA+L/2 ≤ |cap.re| ∧ BB+L/2 ≤ |cap.re| ∧ L/2 ≤ ‖cap-z‖ ∧
      (∀ w,d ≤ ‖GA.path w-z‖) ∧ (∀ w,d ≤ ‖GB.path w-z‖))
    (hInv : ∀ y ∈ Icc 0 h,
      ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a
        (dysonConjugateIf e ((U:ℂ)+(y:ℂ)*I)))⁻¹‖ ≤ Q) :
    let μ := (volume.restrict (Icc 0 h)).prod (volume.restrict J)
    let F := dysonCombinedSecondVerticalCapKernel x GA GB t a b cR cL U S e f
    let C := ‖(2*Real.pi*I:ℂ)*(t:ℂ)^2‖
    let R0 := Real.exp (((a-b)/t)*|(a+b)/2|)
    let R := Real.exp (((a-b)/t)*(BA+|(a+b)/2|))
    let NA := ∫ y,‖GA.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (GA.path y)‖
    let NB := ∫ y,‖GB.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (GB.path y)‖
    Integrable F μ ∧ (∫ p,‖F p‖ ∂μ) ≤
      h*(4*C/L^2)*(R0*(∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a b GA S false f p‖
        ∂(volume : Measure ℝ).prod (volume.restrict J))+Q*((NA+R*NB)/d)*(∫ r in J,‖deriv S r‖)) := by
  intro μ F C R0 R NA NB
  let ν := (volume : Measure ℝ).restrict J
  let η := (volume : Measure ℝ).restrict (Icc 0 h)
  let g := fun r => ∫ y,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a b GA S false f (y,r)‖
  let A := 4*C/L^2
  let B := (NA+R*NB)/d
  have hA : 0 ≤ A := by dsimp only [A,C];positivity
  have hB : 0 ≤ B := by
    have hNA : 0 ≤ NA := integral_nonneg (fun _ => norm_nonneg _)
    have hNB : 0 ≤ NB := integral_nonneg (fun _ => norm_nonneg _)
    dsimp only [B,R]
    positivity
  have hQ : 0 ≤ Q := (norm_nonneg _).trans (hInv 0 ⟨le_rfl,hh⟩)
  have hg : Integrable g ν := hSingle.integral_norm_prod_right
  have hMajorI : Integrable (fun p : ℝ×ℝ => A*(R0*g p.2+Q*B*‖deriv S p.2‖)) μ :=
    (((hg.const_mul R0).add (hSpeed.const_mul (Q*B))).comp_snd η).const_mul A
  have hPair : Measurable (fun p : ℝ×ℝ =>
      (dysonConjugateIf f (S p.2),dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I))) := by
    have hSM := hS.continuous.measurable
    have he := (continuous_dysonConjugateIf e).measurable
    have hf := (continuous_dysonConjugateIf f).measurable
    fun_prop
  have hMeas : AEStronglyMeasurable F μ := by
    have hI : Measurable (fun p : ℝ×ℝ => dysonConjugateIf e I) := measurable_const
    have hD : Measurable (fun p : ℝ×ℝ => dysonConjugateIf f (deriv S p.2)) :=
      (continuous_dysonConjugateIf f).measurable.comp ((measurable_deriv S).comp measurable_snd)
    exact ((hI.mul hD).mul ((measurable_dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL).comp hPair)).aestronglyMeasurable
  have hAE : ∀ᵐ p : ℝ×ℝ ∂μ,p.1 ∈ Icc 0 h ∧ p.2 ∈ J :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_Icc.preimage measurable_fst).inter (hJ.preimage measurable_snd))).2
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hy =>
        (ae_restrict_mem hJ).mono fun _ hr => ⟨hy,hr⟩)
  have hDom : ∀ᵐ p : ℝ×ℝ ∂μ,‖F p‖ ≤ A*(R0*g p.2+Q*B*‖deriv S p.2‖) := by
    filter_upwards [hAE] with p hp
    rcases hGeom p.1 hp.1 p.2 hp.2 with ⟨hCN,hZN,hCA,hCB,hRC,hRZ,hLC,hLZ,hEA,hEB,hGap,hDA,hDB⟩
    have hK := norm_dyson_combined_cross_far_left_cap_second_le x ht hab hL hd GA GB hBA hVA hMA hBB hVB hMB
      cR cL (dysonConjugateIf e ((U:ℂ)+(p.1:ℂ)*I)) (dysonConjugateIf f (S p.2))
      hCN hZN hCA hCB hRC hRZ hLC hLZ (by cases e <;> simpa [dysonConjugateIf] using hCapNonpos) hEA hEB hGap hDA hDB
    have hN := mul_le_mul_of_nonneg_left hK (norm_nonneg (deriv S p.2))
    have hInvP := hInv p.1 hp.1
    have hQMul := mul_le_mul_of_nonneg_right hInvP hB
    have hQSpeed := mul_le_mul_of_nonneg_right hQMul (norm_nonneg (deriv S p.2))
    have hQASpeed := mul_le_mul_of_nonneg_left hQSpeed hA
    dsimp only [F,dysonCombinedSecondVerticalCapKernel]
    simp only [norm_mul,norm_dysonConjugateIf,norm_I,one_mul]
    dsimp only [A,B,C,R0,R,NA,NB,g] at *
    rw [integral_norm_dysonGraphColoredGaussianSinglePoleNativeProduct]
    nlinarith only [hN,hQASpeed]
  have hFI : Integrable F μ := hMajorI.mono' hMeas hDom
  refine ⟨hFI,?_⟩
  have hInt := integral_mono_ae hFI.norm hMajorI hDom
  have hValue : (∫ p : ℝ×ℝ,A*(R0*g p.2+Q*B*‖deriv S p.2‖) ∂μ)=
      h*A*(R0*(∫ p,‖dysonGraphColoredGaussianSinglePoleNativeProduct x t a b GA S false f p‖
        ∂(volume : Measure ℝ).prod ν)+Q*B*(∫ r in J,‖deriv S r‖)) := by
    rw [integral_prod _ hMajorI]
    simp only [integral_const_mul]
    rw [integral_add (hg.const_mul R0) (hSpeed.const_mul (Q*B))]
    simp only [integral_const_mul]
    rw [←integral_prod_symm _ hSingle.norm]
    have hVol : (volume.restrict (Icc (0:ℝ) h)).real univ=h := by
      simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hh]
    simp only [integral_const,smul_eq_mul,hVol]
    dsimp only [ν]
    ring
  exact hInt.trans_eq hValue

end
end AggarwalHuang
