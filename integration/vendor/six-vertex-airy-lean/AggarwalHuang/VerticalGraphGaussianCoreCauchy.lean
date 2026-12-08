import AggarwalHuang.VerticalGraphCompactComplementPoleBound
import AggarwalHuang.DysonGraphColoredGaussianSinglePoleNativeProduct
import AggarwalHuang.TwoParameterJacobian

/-! # Gaussian weights on a genuine compact graph--curve Cauchy integral -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

theorem VerticalGraph.integrable_gaussian_value (G : VerticalGraph) {B : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    Integrable (fun y => ‖gaussianInverseHeatIntegrand p t E (G.path y)‖) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hBound 0)
  obtain ⟨g,hgI,_,_,hg⟩ := exists_gaussianInverseHeatIntegrand_strip_bound p ht E (-B) B
  have hC := (differentiable_gaussianInverseHeatIntegrand p t E).continuous.comp G.continuous_path
  apply hgI.mono' hC.norm.aestronglyMeasurable
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  change ‖gaussianInverseHeatIntegrand p t E (G.path y)‖ ≤ g y
  rw [G.path_eq_linePoint y]
  exact hg (G.path y).re (by rw [uIcc_of_le (by linarith only [hB])];exact abs_le.mp (hBound y)) y

theorem VerticalGraph.integrable_gaussian_weighted_core_cauchy
    {n : ℕ} (x : Fin n → ℝ) {t a b : ℝ} (ht : 0 < t) (E : ℝ)
    (G : VerticalGraph) {B : ℝ} (hBound : ∀ y,|(G.path y).re| ≤ B)
    (S : ℝ → ℂ) (hS : Continuous S) {O : Set ℝ} (hO : IsOpen O) (hOB : Bornology.IsBounded O)
    (hCollision : ∀ y : ℝ,∀ r ∈ Icc a b,G.path y=S r → y ∈ O)
    (hLocal : IntegrableOn (fun p : ℝ×ℝ => ‖G.path p.1-S p.2‖⁻¹)
      (O ×ˢ Icc a b) ((volume : Measure ℝ).prod volume)) :
    IntegrableOn (fun p : ℝ×ℝ =>
      ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (G.path p.1)‖*‖G.path p.1-S p.2‖⁻¹)
      (univ ×ˢ Icc a b) ((volume : Measure ℝ).prod volume) := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let V := fun y => ‖F (G.path y)‖
  let W := fun p : ℝ×ℝ => V p.1*‖G.path p.1-S p.2‖⁻¹
  have hFC : Continuous (fun y => F (G.path y)) :=
    (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.comp G.continuous_path
  have hVI : Integrable V := G.integrable_gaussian_value hBound _ ht E
  have hWM : Measurable W :=
    (hFC.norm.measurable.comp measurable_fst).mul
      (((G.continuous_path.measurable.comp measurable_fst).sub (hS.measurable.comp measurable_snd)).norm.inv)
  obtain ⟨H,hH⟩ := hOB.exists_norm_le
  obtain ⟨C₀,hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hFC.continuousOn : ContinuousOn (fun y => F (G.path y)) (Icc (-H) H))
  have hLocalDom : ∀ᵐ p : ℝ×ℝ ∂(((volume : Measure ℝ).prod volume).restrict (O ×ˢ Icc a b)),
      ‖W p‖ ≤ max C₀ 0*‖G.path p.1-S p.2‖⁻¹ := by
    filter_upwards [ae_restrict_mem (hO.measurableSet.prod measurableSet_Icc)] with p hp
    have hY : p.1 ∈ Icc (-H) H := abs_le.mp (by simpa only [Real.norm_eq_abs] using hH p.1 hp.1)
    have hV : V p.1 ≤ max C₀ 0 := (hC₀ p.1 hY).trans (le_max_left _ _)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))]
    exact mul_le_mul_of_nonneg_right hV (inv_nonneg.mpr (norm_nonneg _))
  have hLocalI : IntegrableOn W (O ×ˢ Icc a b) ((volume : Measure ℝ).prod volume) :=
    (hLocal.const_mul (max C₀ 0)).mono' hWM.aestronglyMeasurable hLocalDom
  obtain ⟨C,hC,hInv⟩ := G.exists_inverse_norm_bound_compact_arc_outside S hS.continuousOn hO hCollision
  have hMajor : IntegrableOn (fun p : ℝ×ℝ => C*V p.1) (univ ×ˢ Icc a b)
      ((volume : Measure ℝ).prod volume) := by
    have hI := (hVI.mul_prod (integrable_const (1:ℝ) :
      Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Icc a b)))).const_mul C
    simpa only [mul_one,←Measure.prod_restrict,Measure.restrict_univ,IntegrableOn] using hI
  have hCompMajor := hMajor.mono_set (show Oᶜ ×ˢ Icc a b ⊆ univ ×ˢ Icc a b from fun p hp => ⟨mem_univ _,hp.2⟩)
  have hCompDom : ∀ᵐ p : ℝ×ℝ ∂(((volume : Measure ℝ).prod volume).restrict (Oᶜ ×ˢ Icc a b)),
      ‖W p‖ ≤ C*V p.1 := by
    filter_upwards [ae_restrict_mem (hO.isClosed_compl.measurableSet.prod measurableSet_Icc)] with p hp
    have hPole := hInv p.1 hp.1 p.2 hp.2
    rw [norm_inv] at hPole
    dsimp only [W]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))]
    exact (mul_le_mul_of_nonneg_left hPole (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hCompI : IntegrableOn W (Oᶜ ×ˢ Icc a b) ((volume : Measure ℝ).prod volume) :=
    hCompMajor.mono' hWM.aestronglyMeasurable hCompDom
  have hUnion := hLocalI.union hCompI
  have hEq : (O ×ˢ Icc a b) ∪ (Oᶜ ×ˢ Icc a b)=univ ×ˢ Icc a b := by
    ext p
    simp only [mem_union,mem_prod,mem_compl_iff,mem_univ,true_and]
    tauto
  rwa [hEq] at hUnion

end
end AggarwalHuang
