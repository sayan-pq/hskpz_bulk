import AggarwalHuang.DysonExponentialCoreFarPointGeometry
import AggarwalHuang.DysonBareGaussianPairFarIntegral

/-! # The genuine exponential three-pole phase integrand on a tiny core and two far sheets -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

/-- The phase integrand before the descent-sheet orientation sign. -/
def dysonExponentialCoreFarPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (S : ℝ → ℂ) (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ : ℂ)
    (e f g : Bool) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  let w := dysonConjugateIf e (positiveCurveExtension W s₁ p.2.1)
  let z := dysonConjugateIf f (positiveCurveExtension Z s₂ p.2.2)
  let c := dysonConjugateIf g (S p.1)
  let dw := dysonConjugateIf e ((deriv (finiteDysonPhase t a x)
    (positiveCurveExtension W s₁ p.2.1))⁻¹)
  let dz := dysonConjugateIf f ((deriv (finiteDysonPhase t b x)
    (positiveCurveExtension Z s₂ p.2.2))⁻¹)
  let dc := dysonConjugateIf g (deriv S p.1)
  dc*dw*dz*(Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*
    Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/
        ((w-c)*(w-z)*(c-z))

theorem measurable_dysonExponentialCoreFarPhaseKernel {n : ℕ}
    (x : Fin n → ℝ) (t a b : ℝ) (S : ℝ → ℂ) (hS : Continuous S)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ : ℂ) (e f g : Bool) :
    Measurable (dysonExponentialCoreFarPhaseKernel x t a b S W Z s₁ s₂ e f g) := by
  have hW := (measurable_positiveComplexCurveExtension W s₁).comp
    (measurable_fst.comp measurable_snd : Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.1))
  have hZ := (measurable_positiveComplexCurveExtension Z s₂).comp
    (measurable_snd.comp measurable_snd : Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.2))
  have hCore := hS.measurable.comp (measurable_fst : Measurable (fun p : ℝ × (ℝ × ℝ) => p.1))
  have hDW := (measurable_deriv (finiteDysonPhase t a x)).comp hW
  have hDZ := (measurable_deriv (finiteDysonPhase t b x)).comp hZ
  have hDC := (measurable_deriv S).comp (measurable_fst : Measurable (fun p : ℝ × (ℝ × ℝ) => p.1))
  have he := (continuous_dysonConjugateIf e).measurable
  have hf := (continuous_dysonConjugateIf f).measurable
  have hg := (continuous_dysonConjugateIf g).measurable
  have hFa : Measurable (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a) :=
    (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
  have hFb : Measurable (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b) :=
    (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
  exact ((((hg.comp hDC).mul (he.comp hDW.inv)).mul (hf.comp hDZ.inv)).mul
    (((measurable_const.mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (hg.comp hCore)))).mul (hFa.comp (he.comp hW))).div
        (hFb.comp (hf.comp hZ)))).div
    ((((he.comp hW).sub (hg.comp hCore)).mul ((he.comp hW).sub (hf.comp hZ))).mul
      ((hg.comp hCore).sub (hf.comp hZ)))

theorem DysonDescentGraphPhaseData.exponential_core_far_phase_kernel_bound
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
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ q,0 < (Z q).im)
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (l e f g : Bool) (p : ℝ × (ℝ × ℝ))
    (hp : p ∈ Icc (-(dysonResidueRadialCutoff x u₁ v₁ P/30)) (dysonResidueRadialCutoff x u₁ v₁ P/30) ×ˢ
      (Ioi (100*(P^2)⁻¹) ×ˢ Ioi (100*(P^2)⁻¹))) :
    let a := dysonGraphEdge t x u₁ v₁
    let b := dysonGraphEdge t x u₂ v₂
    ‖dysonExponentialCoreFarPhaseKernel x t a b S (D.sheet l) Z
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g p‖ ≤
        (12/dysonResidueRadialCutoff x u₁ v₁ P)*
          ‖dysonColoredGaussianPairPhaseKernel x t a b b (D.sheet l) Z
            (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f p.2‖ := by
  intro a b
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hq : 0 < p.2.1 := by have h := hp.2.1;change 100*(P^2)⁻¹<p.2.1 at h;linarith only [h,hε]
  have hr : 0 < p.2.2 := by have h := hp.2.2;change 100*(P^2)⁻¹<p.2.2 at h;linarith only [h,hε]
  let q : Ioi (0:ℝ) := ⟨p.2.1,hq⟩
  let r : Ioi (0:ℝ) := ⟨p.2.2,hr⟩
  have hZFar : 100*(P^2)⁻¹ ≤ ‖finiteDysonPhase t b x (Z r)-
      finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)‖ := by
    rw [hZPhase,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact hp.2.2.le
  have hGeom := D.exponential_core_far_point_geometry (hv₂ := hv₂) (hMass₂ := hMass₂)
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv
    hA hAP hX ha hShift hCenters S hDiff hDeriv hUpper hPhase (abs_le.mpr hp.1) l q hp.2.1.le
    (hZUpper r).le hZFar e f g
  have hRad : 0 < dysonResidueRadialCutoff x u₁ v₁ P :=
    (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1
  have h := norm_dyson_exponential_three_pole_le_gaussian_pair x ht a b hRad hGeom.2.1 hGeom.2.2.1 hGeom.2.2.2
    (dw := dysonConjugateIf e ((deriv (finiteDysonPhase t a x) (D.sheet l q))⁻¹))
    (dz := dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (Z r))⁻¹))
    (dc := dysonConjugateIf g (deriv S p.1))
  dsimp only [dysonExponentialCoreFarPhaseKernel,dysonColoredGaussianPairPhaseKernel]
  rw [positiveCurveExtension_of_pos (D.sheet l) _ hq,positiveCurveExtension_of_pos Z _ hr]
  calc
    _ ≤ (6/dysonResidueRadialCutoff x u₁ v₁ P)*‖dysonConjugateIf g (deriv S p.1)‖*
      ‖dysonConjugateIf e ((deriv (finiteDysonPhase t a x) (D.sheet l q))⁻¹)*
        dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (Z r))⁻¹)*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e (D.sheet l q))/
          gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f (Z r)))/
            (dysonConjugateIf e (D.sheet l q)-dysonConjugateIf f (Z r))^2‖ := h
    _ ≤ _ := by
      rw [norm_dysonConjugateIf]
      have hMul := mul_le_mul_of_nonneg_left hGeom.1
        (show 0 ≤ 6/dysonResidueRadialCutoff x u₁ v₁ P by positivity)
      convert mul_le_mul_of_nonneg_right hMul (norm_nonneg _) using 1
      ring

end
end AggarwalHuang
