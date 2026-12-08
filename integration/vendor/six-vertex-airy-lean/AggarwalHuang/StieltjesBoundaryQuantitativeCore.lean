import AggarwalHuang.StieltjesBoundaryHeightRegularity

/-!
# An explicit positive-height observation neighborhood

The global height-cube bound and the height-weighted inverse derivative give
a source-independent radius for an actual boundary contour to stay close to
any of its positive-height points.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem stieltjesBoundaryObservation_quantitative_core
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {E r : ℝ} (hPos : 0 < (stieltjesBoundaryObservationPath μ hμ hτ E).im)
    (hDist : |r-E| ≤ (stieltjesBoundaryObservationPath μ hμ hτ E).im^3/
      (16000*τ*μ.real univ)) :
    let v := (stieltjesBoundaryObservationPath μ hμ hτ E).im
    v/2 ≤ (stieltjesBoundaryObservationPath μ hμ hτ r).im ∧
      ‖stieltjesBoundaryObservationPath μ hμ hτ r-
        stieltjesBoundaryObservationPath μ hμ hτ E‖ ≤ v/8000 := by
  intro v
  let W := stieltjesBoundaryObservationPath μ hμ hτ
  have hM : 0 < μ.real univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)
  have hA : 0 < τ*μ.real univ := mul_pos hτ hM
  have hHeight (q : ℝ) (hq : q ∈ uIcc E r) : v/2 ≤ (W q).im := by
    have hVar := abs_stieltjesBoundaryHeightCube_sub_le μ hμ hτ E q
    have hqDist : |q-E| ≤ v^3/(16000*τ*μ.real univ) :=
      (abs_sub_left_of_mem_uIcc hq).trans hDist
    have hBudget : (3/2:ℝ)*τ*μ.real univ*(v^3/(16000*τ*μ.real univ)) = (3/32000:ℝ)*v^3 := by
      field_simp
      ring
    have hVar' : |(W q).im^3-v^3| ≤ (3/32000:ℝ)*v^3 := by
      apply hVar.trans
      exact (mul_le_mul_of_nonneg_left hqDist (by positivity)).trans_eq hBudget
    by_contra! hBad
    have hCube : (W q).im^3 ≤ (v/2)^3 := by
      gcongr
      exact stieltjesBoundaryObservation_im_nonneg μ hμ hτ q
    have hV : 0 < v^3 := pow_pos hPos 3
    have hLow := (abs_le.mp hVar').1
    nlinarith only [hCube,hLow,hV]
  refine ⟨hHeight r right_mem_uIcc,?_⟩
  have hNorm := norm_stieltjesBoundaryObservation_sub_le_of_height_lower μ hμ hτ
    (by dsimp only [v]; positivity : 0 < v/2) hHeight
  have hBudget : (τ*μ.real univ/(2*(v/2)^2))*(v^3/(16000*τ*μ.real univ))=v/8000 := by
    field_simp
    ring
  exact hNorm.trans ((mul_le_mul_of_nonneg_left hDist (by positivity)).trans_eq hBudget)

end
end AggarwalHuang
