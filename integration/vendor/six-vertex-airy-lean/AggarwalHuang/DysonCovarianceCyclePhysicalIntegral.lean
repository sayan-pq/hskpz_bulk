import AggarwalHuang.DysonVarianceCyclePhysicalIntegral
import AggarwalHuang.ComplexSeparatedHalflineLaplace

/-!
# The actual variance cycle at two separated physical thresholds

The two boundary observations have independent phase shifts. Restricting
the checked sixfold variance measure proves absolute convergence, and
integrating the physical variables gives the mixed-observation four-pole
cycle used by cross-threshold covariances.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def dysonCovariancePhysicalMeasure (a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi a)).prod (volume.restrict (Iic b))

def dysonCovarianceCycleMeasure (a b : ℝ) : Measure DysonVarianceCycleParameters :=
  (dysonCovariancePhysicalMeasure a b).prod dysonVarianceContourMeasure

instance instSFiniteDysonCovariancePhysicalMeasure (a b : ℝ) :
    SFinite (dysonCovariancePhysicalMeasure a b) := by
  unfold dysonCovariancePhysicalMeasure
  infer_instance

instance instSFiniteDysonCovarianceCycleMeasure (a b : ℝ) :
    SFinite (dysonCovarianceCycleMeasure a b) := by
  unfold dysonCovarianceCycleMeasure
  infer_instance

def dysonCovarianceCycleFourPoleIntegrand {n : ℕ} (x : Fin n → ℝ)
    (t a b cR cL r : ℝ) (q : DysonVarianceContourParameters) : ℂ :=
  let w₁ := (cR:ℂ)+(q.1.1:ℂ)*I
  let z₁ := circleMap (0:ℂ) r q.1.2
  let w₂ := (cL:ℂ)+(q.2.1:ℂ)*I
  let z₂ := circleMap (0:ℂ) r q.2.2
  (z₁*I)*(z₂*I)*(-(t:ℂ)^2*
    Complex.exp (finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁+
      finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂)/
      ((w₁-z₁)*(w₂-z₂)*(w₁-z₂)*(w₂-z₁)))

theorem dysonCovarianceCycleMeasure_le_variance {a b : ℝ} (hab : b ≤ a) :
    dysonCovarianceCycleMeasure a b ≤ dysonVarianceCycleSeparatedMeasure b := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let ν := dysonVarianceContourMeasure
  have hEq (c : ℝ) : (dysonCovariancePhysicalMeasure c b).prod ν=
      (μ.prod ν).restrict ((Ioi c ×ˢ Iic b) ×ˢ univ) := by
    unfold dysonCovariancePhysicalMeasure
    rw [Measure.prod_restrict]
    conv_lhs => rw [←Measure.restrict_univ (μ := ν)]
    rw [Measure.prod_restrict]
  change (dysonCovariancePhysicalMeasure a b).prod ν ≤
    (dysonCovariancePhysicalMeasure b b).prod ν
  rw [hEq a,hEq b]
  apply Measure.restrict_mono _ le_rfl
  intro q hq
  exact ⟨⟨lt_of_le_of_lt hab hq.1.1,hq.1.2⟩,hq.2⟩

theorem integrable_dysonCovarianceCycleSeparatedIntegrand {n : ℕ} {t cR cL r a b : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| < r) (hab : b ≤ a) :
    Integrable (dysonVarianceCycleSeparatedIntegrand x t b cR cL r)
      (dysonCovarianceCycleMeasure a b) :=
  (integrable_dysonVarianceCycleSeparatedIntegrand ht hr hcR hcL x hx b).mono_measure
    (dysonCovarianceCycleMeasure_le_variance hab)

theorem dysonVarianceCyclePhysicalIntegrand_eq_boundary_phases {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ)
    (w₁ z₁ w₂ z₂ : ℂ) (p : ℝ × ℝ) :
    dysonVarianceCyclePhysicalIntegrand x t w₁ z₁ w₂ z₂ p=
      (Complex.exp (finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁+
        finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂)/((w₁-z₁)*(w₂-z₂)))*
      Complex.exp (-((p.1-a:ℝ):ℂ)*(w₁-z₂)/(t:ℂ)-((p.2-b:ℝ):ℂ)*(w₂-z₁)/(t:ℂ)) := by
  unfold dysonVarianceCyclePhysicalIntegrand
  rw [←Complex.exp_add]
  have hEq : finiteDysonPhase t p.1 x w₁-finiteDysonPhase t p.2 x z₁+
      (finiteDysonPhase t p.2 x w₂-finiteDysonPhase t p.1 x z₂)=
      finiteDysonPhase t a x w₁-finiteDysonPhase t b x z₁+
        finiteDysonPhase t b x w₂-finiteDysonPhase t a x z₂+
        (-((p.1-a:ℝ):ℂ)*(w₁-z₂)/(t:ℂ)-((p.2-b:ℝ):ℂ)*(w₂-z₁)/(t:ℂ)) := by
    unfold finiteDysonPhase
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    ring
  rw [hEq,Complex.exp_add]
  ring

theorem integral_dysonCovarianceCycleSeparatedIntegrand_physical {n : ℕ}
    {t cR cL r : ℝ} (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    (x : Fin n → ℝ) (a b : ℝ) (q : DysonVarianceContourParameters) :
    (∫ p : ℝ × ℝ,dysonVarianceCycleSeparatedIntegrand x t b cR cL r (p,q)
      ∂dysonCovariancePhysicalMeasure a b)=dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r q := by
  obtain ⟨hA,hB⟩ := dysonVarianceCycle_cross_real_signs hr hcR hcL q
  simp only [dysonVarianceCycleSeparatedIntegrand,dysonCovariancePhysicalMeasure,integral_const_mul]
  simp_rw [dysonVarianceCyclePhysicalIntegrand_eq_boundary_phases x ht a b]
  rw [integral_const_mul,integral_exp_separated_halfline ht a b hA hB]
  dsimp only [dysonCovarianceCycleFourPoleIntegrand]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem integrable_dysonCovarianceCycleFourPoleIntegrand {n : ℕ} {t cR cL r a b : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| < r) (hab : b ≤ a) :
    Integrable (dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r) dysonVarianceContourMeasure := by
  have hI := integrable_dysonCovarianceCycleSeparatedIntegrand ht hr hcR hcL x hx hab
  change Integrable (dysonVarianceCycleSeparatedIntegrand x t b cR cL r)
    ((dysonCovariancePhysicalMeasure a b).prod dysonVarianceContourMeasure) at hI
  have hQuad := hI.integral_prod_right
  have hEq : (fun q : DysonVarianceContourParameters =>
      ∫ p : ℝ × ℝ,dysonVarianceCycleSeparatedIntegrand x t b cR cL r (p,q)
        ∂dysonCovariancePhysicalMeasure a b)=dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r :=
    funext (integral_dysonCovarianceCycleSeparatedIntegrand_physical ht hr hcR hcL x a b)
  rwa [hEq] at hQuad

theorem integral_dysonCovarianceCycleSeparatedIntegrand_eq_fourPole {n : ℕ} {t cR cL r a b : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| < r) (hab : b ≤ a) :
    (∫ q : DysonVarianceCycleParameters,dysonVarianceCycleSeparatedIntegrand x t b cR cL r q
      ∂dysonCovarianceCycleMeasure a b)=
      ∫ q : DysonVarianceContourParameters,dysonCovarianceCycleFourPoleIntegrand x t a b cR cL r q
        ∂dysonVarianceContourMeasure := by
  have hI := integrable_dysonCovarianceCycleSeparatedIntegrand ht hr hcR hcL x hx hab
  change Integrable (dysonVarianceCycleSeparatedIntegrand x t b cR cL r)
    ((dysonCovariancePhysicalMeasure a b).prod dysonVarianceContourMeasure) at hI
  change (∫ q : DysonVarianceCycleParameters,dysonVarianceCycleSeparatedIntegrand x t b cR cL r q
    ∂(dysonCovariancePhysicalMeasure a b).prod dysonVarianceContourMeasure)=_
  rw [integral_prod_symm _ hI]
  apply integral_congr_ae
  exact ae_of_all _ (integral_dysonCovarianceCycleSeparatedIntegrand_physical ht hr hcR hcL x a b)

end
end AggarwalHuang
