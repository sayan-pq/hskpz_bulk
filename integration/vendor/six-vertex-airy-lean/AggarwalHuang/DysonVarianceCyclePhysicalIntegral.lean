import AggarwalHuang.DysonVarianceCycleIntegrability

/-!
# Integrating the physical variables before the four contour variables

The physical integration creates both cross poles. Actual absolute
sixfold integrability justifies Fubini and proves that the resulting
four-pole contour integrand is itself integrable.
-/
namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section

abbrev DysonVarianceContourParameters := (ℝ × ℝ) × (ℝ × ℝ)

def dysonVariancePhysicalMeasure (s : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi s)).prod (volume.restrict (Iic s))

def dysonVarianceContourMeasure : Measure DysonVarianceContourParameters :=
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  (volume.prod ν).prod (volume.prod ν)

instance instSFiniteDysonVariancePhysicalMeasure (s : ℝ) : SFinite (dysonVariancePhysicalMeasure s) := by
  unfold dysonVariancePhysicalMeasure
  infer_instance

instance instSFiniteDysonVarianceContourMeasure : SFinite dysonVarianceContourMeasure := by
  unfold dysonVarianceContourMeasure
  infer_instance

@[simp] theorem dysonVarianceCycleSeparatedMeasure_eq_prod (s : ℝ) :
    dysonVarianceCycleSeparatedMeasure s=(dysonVariancePhysicalMeasure s).prod dysonVarianceContourMeasure := rfl

def dysonVarianceCycleFourPoleIntegrand {n : ℕ} (x : Fin n → ℝ)
    (t s cR cL r : ℝ) (q : DysonVarianceContourParameters) : ℂ :=
  let w₁ := (cR:ℂ)+(q.1.1:ℂ)*I
  let z₁ := circleMap (0:ℂ) r q.1.2
  let w₂ := (cL:ℂ)+(q.2.1:ℂ)*I
  let z₂ := circleMap (0:ℂ) r q.2.2
  (z₁*I)*(z₂*I)*(-(t:ℂ)^2*
    Complex.exp (finiteDysonPhase t s x w₁-finiteDysonPhase t s x z₁+
      finiteDysonPhase t s x w₂-finiteDysonPhase t s x z₂)/
      ((w₁-z₁)*(w₂-z₂)*(w₁-z₂)*(w₂-z₁)))

lemma dysonVarianceCycle_cross_real_signs {r cR cL : ℝ}
    (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r) (q : DysonVarianceContourParameters) :
    0 < (((cR:ℂ)+(q.1.1:ℂ)*I)-circleMap (0:ℂ) r q.2.2).re ∧
      (((cL:ℂ)+(q.2.1:ℂ)*I)-circleMap (0:ℂ) r q.1.2).re < 0 := by
  have hZR : ‖circleMap (0:ℂ) r q.2.2‖=r := by simp [abs_of_pos hr]
  have hZL : ‖circleMap (0:ℂ) r q.1.2‖=r := by simp [abs_of_pos hr]
  have hRight := (Complex.re_le_norm (circleMap (0:ℂ) r q.2.2)).trans_eq hZR
  have hLeft := (Complex.abs_re_le_norm (circleMap (0:ℂ) r q.1.2)).trans_eq hZL
  have hLeft' := (abs_le.mp hLeft).1
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
  constructor <;> linarith

theorem integrable_dysonVarianceCycleSeparatedIntegrand_physical {n : ℕ}
    {t cR cL r : ℝ} (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    (x : Fin n → ℝ) (s : ℝ) (q : DysonVarianceContourParameters) :
    Integrable (fun p : ℝ × ℝ => dysonVarianceCycleSeparatedIntegrand x t s cR cL r (p,q))
      (dysonVariancePhysicalMeasure s) := by
  obtain ⟨hA,hB⟩ := dysonVarianceCycle_cross_real_signs hr hcR hcL q
  have hI := (integrableOn_dysonVarianceCyclePhysicalIntegrand x ht s hA hB).const_mul
    ((circleMap (0:ℂ) r q.1.2*I)*(circleMap (0:ℂ) r q.2.2*I))
  simpa only [dysonVarianceCycleSeparatedIntegrand,dysonVariancePhysicalMeasure,
    Measure.prod_restrict] using hI

theorem integral_dysonVarianceCycleSeparatedIntegrand_physical {n : ℕ}
    {t cR cL r : ℝ} (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    (x : Fin n → ℝ) (s : ℝ) (q : DysonVarianceContourParameters) :
    (∫ p : ℝ × ℝ,dysonVarianceCycleSeparatedIntegrand x t s cR cL r (p,q)
      ∂dysonVariancePhysicalMeasure s)=dysonVarianceCycleFourPoleIntegrand x t s cR cL r q := by
  obtain ⟨hA,hB⟩ := dysonVarianceCycle_cross_real_signs hr hcR hcL q
  simp only [dysonVarianceCycleSeparatedIntegrand,dysonVariancePhysicalMeasure,
    Measure.prod_restrict,integral_const_mul]
  rw [integral_dysonVarianceCyclePhysicalIntegrand x ht s hA hB]
  rfl

theorem integrable_dysonVarianceCycleFourPoleIntegrand {n : ℕ} {t cR cL r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| < r) (s : ℝ) :
    Integrable (dysonVarianceCycleFourPoleIntegrand x t s cR cL r) dysonVarianceContourMeasure := by
  have hI := integrable_dysonVarianceCycleSeparatedIntegrand ht hr hcR hcL x hx s
  change Integrable (dysonVarianceCycleSeparatedIntegrand x t s cR cL r)
    ((dysonVariancePhysicalMeasure s).prod dysonVarianceContourMeasure) at hI
  have hQuad := hI.integral_prod_right
  have hEq : (fun q : DysonVarianceContourParameters =>
      ∫ p : ℝ × ℝ,dysonVarianceCycleSeparatedIntegrand x t s cR cL r (p,q)
        ∂dysonVariancePhysicalMeasure s)=dysonVarianceCycleFourPoleIntegrand x t s cR cL r :=
    funext (integral_dysonVarianceCycleSeparatedIntegrand_physical ht hr hcR hcL x s)
  rwa [hEq] at hQuad

theorem integral_dysonVarianceCycleSeparatedIntegrand_eq_fourPole {n : ℕ} {t cR cL r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hcR : r < cR) (hcL : cL < -r)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| < r) (s : ℝ) :
    (∫ q : DysonVarianceCycleParameters,dysonVarianceCycleSeparatedIntegrand x t s cR cL r q
      ∂dysonVarianceCycleSeparatedMeasure s)=
      ∫ q : DysonVarianceContourParameters,dysonVarianceCycleFourPoleIntegrand x t s cR cL r q
        ∂dysonVarianceContourMeasure := by
  have hI := integrable_dysonVarianceCycleSeparatedIntegrand ht hr hcR hcL x hx s
  change Integrable (dysonVarianceCycleSeparatedIntegrand x t s cR cL r)
    ((dysonVariancePhysicalMeasure s).prod dysonVarianceContourMeasure) at hI
  change (∫ q : DysonVarianceCycleParameters,dysonVarianceCycleSeparatedIntegrand x t s cR cL r q
    ∂(dysonVariancePhysicalMeasure s).prod dysonVarianceContourMeasure)=_
  rw [integral_prod_symm _ hI]
  apply integral_congr_ae
  exact ae_of_all _ (integral_dysonVarianceCycleSeparatedIntegrand_physical ht hr hcR hcL x s)

end
end AggarwalHuang
