import AggarwalHuang.DysonGraphCountDividedDifference
import AggarwalHuang.DysonMorseComplementCountCancellation

/-! # A lower-pole exact count divided difference whose descent Jacobian cancels -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem VerticalGraph.gaussian_deriv_singlePole_divided_difference
    (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    {u v : ℂ} (hu : (G.path u.im).re ≠ u.re) (hv : (G.path v.im).re ≠ v.re) (huv : u ≠ v) :
    let F := gaussianInverseHeatIntegrand p t E
    let K := fun y => G.velocity y*(deriv F (G.path y)/((G.path y-u)*(G.path y-v)))
    Integrable K ∧
      ((∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-v)))-
        (∫ y,G.velocity y*(deriv F (G.path y)/(G.path y-u))))/(v-u)=∫ y,K y := by
  intro F K
  have hIu : Integrable (fun y => G.velocity y*(deriv F (G.path y)/(G.path y-u))) := by
    rw [show deriv F=gaussianInverseHeatIntegrand (gaussianInverseHeatDerivativePolynomial p t E) t E from
      deriv_gaussianInverseHeatIntegrand_eq p ht E]
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hVel hM
      (gaussianInverseHeatDerivativePolynomial p t E) ht E u hu 1
  have hIv : Integrable (fun y => G.velocity y*(deriv F (G.path y)/(G.path y-v))) := by
    rw [show deriv F=gaussianInverseHeatIntegrand (gaussianInverseHeatDerivativePolynomial p t E) t E from
      deriv_gaussianInverseHeatIntegrand_eq p ht E]
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hVel hM
      (gaussianInverseHeatDerivativePolynomial p t E) ht E v hv 1
  have hPoint (y : ℝ) :
      (G.velocity y*(deriv F (G.path y)/(G.path y-v))-
        G.velocity y*(deriv F (G.path y)/(G.path y-u)))/(v-u)=K y := by
    dsimp only [K]
    field_simp [sub_ne_zero.mpr (G.path_ne hu y),sub_ne_zero.mpr (G.path_ne hv y),sub_ne_zero.mpr (Ne.symm huv)]
    ring
  refine ⟨((hIv.sub hIu).div_const (v-u)).congr (ae_of_all _ hPoint),?_⟩
  rw [←integral_sub hIv hIu,←integral_div]
  exact integral_congr_ae (ae_of_all _ hPoint)

def dysonGraphCountSinglePoleDividedDifferenceIntegrand {n : ℕ} (x : Fin n → ℝ)
    (t E : ℝ) (G : VerticalGraph) (u v : ℂ) (y : ℝ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  G.velocity y*deriv F (G.path y)*
    ((F u)⁻¹/((G.path y-u)*(G.path y-v))+dslope (fun z => (F z)⁻¹) u v/(G.path y-v))

theorem integrable_dysonGraphCountSinglePoleDividedDifferenceIntegrand_and_integral_eq {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) {u v : ℂ}
    (hu : (G.path u.im).re ≠ u.re) (hv : (G.path v.im).re ≠ v.re) (huv : u ≠ v) :
    Integrable (dysonGraphCountSinglePoleDividedDifferenceIntegrand x t E G u v) ∧
      (∫ y,dysonGraphCountSinglePoleDividedDifferenceIntegrand x t E G u v y)=
        dslope (dysonGraphCountIntegrand x t E G) u v := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let A := fun y => G.velocity y*(deriv F (G.path y)/((G.path y-u)*(G.path y-v)))
  let D := fun y => G.velocity y*(deriv F (G.path y)/(G.path y-v))
  obtain ⟨hAI,hJ⟩ := G.gaussian_deriv_singlePole_divided_difference hB hVel hM (dysonStartingPolynomial x) ht E hu hv huv
  have hDI : Integrable D := by
    change Integrable (fun y => G.velocity y*(deriv F (G.path y)/(G.path y-v)))
    rw [show deriv F=gaussianInverseHeatIntegrand (gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial x) t E) t E from
      deriv_gaussianInverseHeatIntegrand_eq _ ht E]
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hVel hM
      (gaussianInverseHeatDerivativePolynomial (dysonStartingPolynomial x) t E) ht E v hv 1
  have hPoint (y : ℝ) : dysonGraphCountSinglePoleDividedDifferenceIntegrand x t E G u v y=
      (F u)⁻¹*A y+dslope (fun z => (F z)⁻¹) u v*D y := by
    dsimp only [dysonGraphCountSinglePoleDividedDifferenceIntegrand,A,D,F]
    ring
  have hI := ((hAI.const_mul (F u)⁻¹).add (hDI.const_mul (dslope (fun z => (F z)⁻¹) u v))).congr
    (ae_of_all _ fun y => (hPoint y).symm)
  refine ⟨hI,?_⟩
  simp_rw [hPoint]
  rw [integral_add (hAI.const_mul (F u)⁻¹) (hDI.const_mul (dslope (fun z => (F z)⁻¹) u v)),
    integral_const_mul,integral_const_mul]
  rw [dslope_of_ne _ (Ne.symm huv),slope_def_field,dslope_of_ne _ (Ne.symm huv),slope_def_field,←hJ]
  dsimp only [dysonGraphCountIntegrand,A,D,F]
  ring

theorem dyson_phase_velocity_deriv_gaussian_count_cancellation {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hσ : σ ≠ 0) (hq : 0 < q)
    {w : ℂ} (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((σ*q:ℝ):ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ((σ:ℂ)*(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹)*deriv F w=(σ:ℂ)*F w := by
  intro F
  have hOff : w ≠ stieltjesSpectralPoint u v := by
    intro he
    rw [he] at hPhase
    have h := congrArg Complex.re hPhase
    simp only [Complex.add_re,Complex.ofReal_re] at h
    exact mul_ne_zero hσ hq.ne' (by linarith only [h])
  have hDer := deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass hw hOff
  rw [deriv_gaussianInverseHeat_eq_mul_deriv_phase_upper x ht _ hw]
  calc
    _ = (σ:ℂ)*F w*((deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹*
        deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hDer,mul_one]

end
end AggarwalHuang
