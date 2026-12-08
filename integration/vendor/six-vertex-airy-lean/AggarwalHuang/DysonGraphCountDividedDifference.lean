import AggarwalHuang.DysonGraphCountExtension

/-! # Exact divided differences of the actual graph count transform

The phase-independent double-pole difference cancels its apparent outer
pole algebraically. Genuine Gaussian graph integrability justifies each
resulting integral; no outer rate or contour estimate is assumed.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem VerticalGraph.gaussian_doublePole_divided_difference
    (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    {u v : ℂ} (hu : (G.path u.im).re ≠ u.re) (hv : (G.path v.im).re ≠ v.re) (huv : u ≠ v) :
    let F := gaussianInverseHeatIntegrand p t E
    let K := fun y => G.velocity y*F (G.path y)*(2*G.path y-u-v)/((G.path y-u)^2*(G.path y-v)^2)
    Integrable K ∧
      ((∫ y,G.velocity y*(F (G.path y)/(G.path y-v)^2))-
        (∫ y,G.velocity y*(F (G.path y)/(G.path y-u)^2)))/(v-u)=∫ y,K y := by
  intro F K
  have hIu := G.integrable_gaussian_div_pole hB hVel hM p ht E u hu 2
  have hIv := G.integrable_gaussian_div_pole hB hVel hM p ht E v hv 2
  have hPoint (y : ℝ) :
      (G.velocity y*(F (G.path y)/(G.path y-v)^2)-G.velocity y*(F (G.path y)/(G.path y-u)^2))/(v-u)=K y := by
    dsimp only [K]
    field_simp [sub_ne_zero.mpr (G.path_ne hu y),sub_ne_zero.mpr (G.path_ne hv y),sub_ne_zero.mpr (Ne.symm huv)]
    ring
  have hKI : Integrable K := ((hIv.sub hIu).div_const (v-u)).congr (ae_of_all _ hPoint)
  refine ⟨hKI,?_⟩
  rw [←integral_sub hIv hIu,←integral_div]
  exact integral_congr_ae (ae_of_all _ hPoint)

theorem dyson_graph_count_divided_difference_eq_two_terms {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) {u v : ℂ}
    (hu : (G.path u.im).re ≠ u.re) (hv : (G.path v.im).re ≠ v.re) (huv : u ≠ v) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    dslope (dysonGraphCountIntegrand x t E G) u v=
      (F u)⁻¹*(∫ y,G.velocity y*F (G.path y)*(2*G.path y-u-v)/((G.path y-u)^2*(G.path y-v)^2))+
      (∫ y,G.velocity y*(F (G.path y)/(G.path y-v)^2))*dslope (fun z => (F z)⁻¹) u v := by
  intro F
  have hJ := (G.gaussian_doublePole_divided_difference hB hVel hM (dysonStartingPolynomial x) ht E hu hv huv).2
  have hHu : dysonGraphCountIntegrand x t E G u=(F u)⁻¹*(∫ y,G.velocity y*(F (G.path y)/(G.path y-u)^2)) := by
    unfold dysonGraphCountIntegrand
    rw [integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole G hB hVel hM
      (dysonStartingPolynomial x) ht E u hu]
  have hHv : dysonGraphCountIntegrand x t E G v=(F v)⁻¹*(∫ y,G.velocity y*(F (G.path y)/(G.path y-v)^2)) := by
    unfold dysonGraphCountIntegrand
    rw [integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole G hB hVel hM
      (dysonStartingPolynomial x) ht E v hv]
  rw [dslope_of_ne _ (Ne.symm huv),slope_def_field,hHu,hHv,←hJ,
    dslope_of_ne _ (Ne.symm huv),slope_def_field]
  ring

def dysonGraphCountDividedDifferenceIntegrand {n : ℕ} (x : Fin n → ℝ)
    (t E : ℝ) (G : VerticalGraph) (u v : ℂ) (y : ℝ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  G.velocity y*F (G.path y)*
    ((F u)⁻¹*(2*G.path y-u-v)/((G.path y-u)^2*(G.path y-v)^2)+
      dslope (fun z => (F z)⁻¹) u v/(G.path y-v)^2)

theorem integrable_dysonGraphCountDividedDifferenceIntegrand_and_integral_eq {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) {u v : ℂ}
    (hu : (G.path u.im).re ≠ u.re) (hv : (G.path v.im).re ≠ v.re) (huv : u ≠ v) :
    Integrable (dysonGraphCountDividedDifferenceIntegrand x t E G u v) ∧
      (∫ y,dysonGraphCountDividedDifferenceIntegrand x t E G u v y)=
        dslope (dysonGraphCountIntegrand x t E G) u v := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let A := fun y => G.velocity y*F (G.path y)*(2*G.path y-u-v)/((G.path y-u)^2*(G.path y-v)^2)
  let D := fun y => G.velocity y*(F (G.path y)/(G.path y-v)^2)
  have hAI : Integrable A := (G.gaussian_doublePole_divided_difference hB hVel hM
    (dysonStartingPolynomial x) ht E hu hv huv).1
  have hDI : Integrable D := G.integrable_gaussian_div_pole hB hVel hM (dysonStartingPolynomial x) ht E v hv 2
  have hPoint (y : ℝ) : dysonGraphCountDividedDifferenceIntegrand x t E G u v y=
      (F u)⁻¹*A y+dslope (fun z => (F z)⁻¹) u v*D y := by
    dsimp only [dysonGraphCountDividedDifferenceIntegrand,A,D,F]
    ring
  have hI := ((hAI.const_mul (F u)⁻¹).add (hDI.const_mul (dslope (fun z => (F z)⁻¹) u v))).congr
    (ae_of_all _ fun y => (hPoint y).symm)
  refine ⟨hI,?_⟩
  simp_rw [hPoint]
  rw [integral_add (hAI.const_mul (F u)⁻¹) (hDI.const_mul (dslope (fun z => (F z)⁻¹) u v)),
    integral_const_mul,integral_const_mul,dyson_graph_count_divided_difference_eq_two_terms x ht E G hB hVel hM hu hv huv]
  dsimp only [A,D,F]
  ring

end
end AggarwalHuang
