import AggarwalHuang.DysonVarianceTwoPoleDeformation

/-! # Uniform compact and exterior bounds for genuine Gaussian graph Cauchy integrals -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem VerticalGraph.integrable_gaussian_numerator (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    Integrable (fun y => G.velocity y*gaussianInverseHeatIntegrand p t E (G.path y)) := by
  have hz : (G.path ((B+1:ℝ):ℂ).im).re ≠ ((B+1:ℝ):ℂ).re := by
    intro he
    have h := hB ((B+1:ℝ):ℂ).im
    simp only [Complex.ofReal_im,Complex.ofReal_re] at he h
    rw [he] at h
    linarith only [h,le_abs_self (B+1)]
  simpa only [pow_zero,div_one] using
    G.integrable_gaussian_div_pole hB hVel hM p ht E ((B+1:ℝ):ℂ) hz 0

theorem VerticalGraph.norm_gaussian_simplePole_integral_le_exterior (G : VerticalGraph) {B M d : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (hd : 0 < d) {z : ℂ} (hExterior : B+d ≤ |z.re|) :
    ‖∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z))‖ ≤
      (∫ y,‖G.velocity y*gaussianInverseHeatIntegrand p t E (G.path y)‖)/d := by
  let N := fun y => G.velocity y*gaussianInverseHeatIntegrand p t E (G.path y)
  have hDen (y : ℝ) : d ≤ ‖G.path y-z‖ := by
    have hTri := abs_sub_abs_le_abs_sub z.re (G.path y).re
    have hReal : d ≤ |(G.path y).re-z.re| := by
      rw [abs_sub_comm]
      linarith only [hExterior,hB y,hTri]
    exact hReal.trans (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (G.path y-z))
  have hz : (G.path z.im).re ≠ z.re := by
    intro he
    have h := hB z.im
    rw [he] at h
    linarith only [h,hExterior,hd]
  have hI : Integrable (fun y => G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z))) := by
    simpa only [pow_one] using G.integrable_gaussian_div_pole hB hVel hM p ht E z hz 1
  have hN := G.integrable_gaussian_numerator hB hVel hM p ht E
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y,‖N y‖/d := integral_mono hI.norm (hN.norm.div_const d) (fun y => by
      have h : ‖N y‖/‖G.path y-z‖ ≤ ‖N y‖/d := div_le_div_of_nonneg_left (norm_nonneg _) hd (hDen y)
      simpa only [N,norm_mul,norm_div,mul_div_assoc] using h)
    _=_ := integral_div d (fun y => ‖N y‖)

theorem VerticalGraph.exists_gaussian_simplePole_compact_bound (G : VerticalGraph) {B M R : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ z : ℂ,‖z‖ ≤ R → (G.path z.im).re ≠ z.re →
      ‖∫ y,G.velocity y*(gaussianInverseHeatIntegrand p t E (G.path y)/(G.path y-z))‖ ≤ C := by
  let F := gaussianInverseHeatIntegrand p t E
  let c := R+1
  have hF : Continuous F := (differentiable_gaussianInverseHeatIntegrand p t E).continuous
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image hF.norm.continuousOn
  let K₀ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right _ _
  have hBound {z : ℂ} (hz : ‖z‖ ≤ R) : ‖F z‖ ≤ K₀ := by
    exact (hK (mem_image_of_mem _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz))).trans (le_max_left _ _)
  let L := ∫ y,‖F (verticalLinePoint c y)‖
  have hFI : Integrable (fun y => F (verticalLinePoint c y)) := integrable_gaussianInverseHeatIntegrand_vertical p ht E c
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨L+‖(2*Real.pi*I:ℂ)‖*K₀,by positivity,?_⟩
  intro z hz hOff
  have hRe : z.re ≤ R := (Complex.re_le_norm z).trans hz
  have hc : z.re < c := by dsimp only [c];linarith only [hRe]
  have hDen (y : ℝ) : 1 ≤ ‖verticalLinePoint c y-z‖ := by
    have h := Complex.abs_re_le_norm (verticalLinePoint c y-z)
    have hAbs : 1 ≤ |c-z.re| := by rw [abs_of_pos (sub_pos.mpr hc)];dsimp only [c];linarith only [hRe]
    exact hAbs.trans (by simpa only [Complex.sub_re,verticalLinePoint_re] using h)
  have hVI : Integrable (fun y => F (verticalLinePoint c y)/(verticalLinePoint c y-z)) := by
    simpa only [pow_one,F,verticalLinePoint] using integrable_gaussianInverseHeatIntegrand_div_vertical p ht E c z hc.ne' 1
  have hV : ‖∫ y,F (verticalLinePoint c y)/(verticalLinePoint c y-z)‖ ≤ L := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono hVI.norm hFI.norm (fun y => ?_))
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (hDen y)
  have hRes : ‖gaussianVerticalGraphPoleResidue G p t E c z‖ ≤ ‖(2*Real.pi*I:ℂ)‖*K₀ := by
    by_cases hCut : (G.path z.im).re < z.re
    · simp only [gaussianVerticalGraphPoleResidue,hCut,hc.not_gt,if_true,if_false,sub_zero,mul_one,norm_mul]
      exact mul_le_mul_of_nonneg_left (hBound hz) (by positivity)
    · simp only [gaussianVerticalGraphPoleResidue,hCut,hc.not_gt,if_false,sub_self,mul_zero,norm_zero]
      positivity
  have hEq : (∫ y,G.velocity y*(F (G.path y)/(G.path y-z)))=
      I*(∫ y,F (verticalLinePoint c y)/(verticalLinePoint c y-z))-gaussianVerticalGraphPoleResidue G p t E c z := by
    have h := integral_gaussian_verticalGraph_simplePole_sub_eq_any_vertical G hB hVel hM p ht E c z hOff hc.ne'
    change I*(∫ y,F (verticalLinePoint c y)/(verticalLinePoint c y-z))-
      (∫ y,G.velocity y*(F (G.path y)/(G.path y-z)))=_ at h
    linear_combination -h
  rw [hEq]
  exact (norm_sub_le _ _).trans (add_le_add (by simpa only [norm_mul,norm_I,one_mul] using hV) hRes)

end
end AggarwalHuang
