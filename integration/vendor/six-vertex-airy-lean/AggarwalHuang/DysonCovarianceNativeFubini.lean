import AggarwalHuang.DysonCovarianceOuterTransfer
import AggarwalHuang.DysonArcProductIntegrability

/-!
# Genuine four-variable absolute integrability on native outer arcs

The vertical lines are separated in real part from both compact arc
images. Gaussian decay controls the two unbounded variables, while
actual native velocity integrability controls the outer parameters.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

set_option maxHeartbeats 1000000

theorem DysonContourArc.intervalIntegrable_outer_of_product_integrable
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d) (K : ℂ → ℂ → ℂ)
    (hI : Integrable (fun p : ℝ × ℝ => γ.velocity p.1*δ.velocity p.2*K (γ.path p.1) (δ.path p.2))
      (((volume : Measure ℝ).restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    IntervalIntegrable (fun r => γ.velocity r*δ.integral (fun w => K (γ.path r) w)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  apply hI.integral_prod_left.congr
  exact ae_of_all _ fun r => by
    change (∫ s in Ioc c d,γ.velocity r*δ.velocity s*K (γ.path r) (δ.path s))=
      γ.velocity r*(∫ s in c..d,δ.velocity s*K (γ.path r) (δ.path s))
    rw [intervalIntegral.integral_of_le hcd,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by ring

theorem DysonContourArc.intervalIntegrable_outer_product_measure_sections
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [SFinite ν] (K : α → ℂ → ℂ → ℂ)
    (hI : Integrable (fun p : (ℝ × ℝ) × α => γ.velocity p.1.1*δ.velocity p.1.2*
      K p.2 (γ.path p.1.1) (δ.path p.1.2))
      ((((volume : Measure ℝ).restrict (Ioc a b)).prod (volume.restrict (Ioc c d))).prod ν)) :
    IntervalIntegrable (fun r => γ.velocity r*δ.integral (fun w => ∫ q,K q (γ.path r) w ∂ν)) volume a b := by
  apply γ.intervalIntegrable_outer_of_product_integrable hab hcd δ (fun z w => ∫ q,K q z w ∂ν)
  apply hI.integral_prod_left.congr
  exact ae_of_all _ fun p => by
    change (∫ q,γ.velocity p.1*δ.velocity p.2*K q (γ.path p.1) (δ.path p.2) ∂ν)=
      γ.velocity p.1*δ.velocity p.2*(∫ q,K q (γ.path p.1) (δ.path p.2) ∂ν)
    rw [←integral_const_mul]

theorem DysonContourArc.integrable_and_integral_product_measure_swap
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [SFinite ν] (K : α → ℂ → ℂ → ℂ)
    (hI : Integrable (fun p : (ℝ × ℝ) × α => γ.velocity p.1.1*δ.velocity p.1.2*
      K p.2 (γ.path p.1.1) (δ.path p.1.2))
      ((((volume : Measure ℝ).restrict (Ioc a b)).prod (volume.restrict (Ioc c d))).prod ν)) :
    Integrable (fun q => γ.integral (fun z => δ.integral (fun w => K q z w))) ν ∧
    γ.integral (fun z => δ.integral (fun w => ∫ q,K q z w ∂ν))=
      ∫ q,γ.integral (fun z => δ.integral (fun w => K q z w)) ∂ν := by
  let μ₁ := (volume : Measure ℝ).restrict (Ioc a b)
  let μ₂ := (volume : Measure ℝ).restrict (Ioc c d)
  let μ := μ₁.prod μ₂
  let f (p : (ℝ × ℝ) × α) := γ.velocity p.1.1*δ.velocity p.1.2*K p.2 (γ.path p.1.1) (δ.path p.1.2)
  have hFI : Integrable f (μ.prod ν) := hI
  have hPull (r s : ℝ) : (∫ q,f ((r,s),q) ∂ν)=
      γ.velocity r*(δ.velocity s*∫ q,K q (γ.path r) (δ.path s) ∂ν) := by
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by dsimp only [f];ring
  have hLeft : (∫ p : ℝ × ℝ,∫ q,f (p,q) ∂ν ∂μ)=
      γ.integral (fun z => δ.integral (fun w => ∫ q,K q z w ∂ν)) := by
    rw [integral_prod _ hFI.integral_prod_left]
    unfold DysonContourArc.integral
    simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      simp_rw [hPull]
      rw [integral_const_mul]
  have hRight : (fun q : α => ∫ p : ℝ × ℝ,f (p,q) ∂μ)=ᵐ[ν]
      (fun q => γ.integral (fun z => δ.integral (fun w => K q z w))) := by
    filter_upwards [hFI.prod_left_ae] with q hq
    rw [integral_prod _ hq]
    unfold DysonContourArc.integral
    simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      change (∫ s,f ((r,s),q) ∂μ₂)=γ.velocity r*(∫ s,δ.velocity s*K q (γ.path r) (δ.path s) ∂μ₂)
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun s => by dsimp only [f];ring
  exact ⟨hFI.integral_prod_right.congr hRight,
    hLeft.symm.trans ((integral_integral_swap hFI).trans (integral_congr_ae hRight))⟩

theorem DysonContourArc.integrable_covarianceGaussian_product
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E₁ E₂ : ℝ)
    {L U cR cL : ℝ} (hRight : U < cR) (hLeft : cL < L)
    (hγReal : ∀ r ∈ Icc a b,(γ.path r).re ∈ Icc L U)
    (hδReal : ∀ s ∈ Icc c d,(δ.path s).re ∈ Icc L U)
    (hγNodes : ∀ r ∈ Icc a b,∀ i,γ.path r ≠ (x i:ℂ))
    (hδNodes : ∀ s ∈ Icc c d,∀ i,δ.path s ≠ (x i:ℂ)) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => γ.velocity p.1.1*δ.velocity p.1.2*
      dysonCovarianceGaussianOuterKernel x t E₁ E₂ (verticalLinePoint cR p.2.1)
        (verticalLinePoint cL p.2.2) (γ.path p.1.1) (δ.path p.1.2))
      ((((volume : Measure ℝ).restrict (Ioc a b)).prod (volume.restrict (Ioc c d))).prod (volume.prod volume)) := by
  let μ₁ := (volume : Measure ℝ).restrict (Ioc a b)
  let μ₂ := (volume : Measure ℝ).restrict (Ioc c d)
  let μ := μ₁.prod μ₂
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let F₁ := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₁
  let F₂ := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E₂
  have hF₁ : Continuous F₁ := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hF₂ : Continuous F₂ := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hC₁ : ContinuousOn (fun r => (F₂ (γ.path r))⁻¹) (Icc a b) :=
    (hF₂.comp_continuousOn γ.continuousOn_path).inv₀ (fun r hr =>
      gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E₂ (γ.path r) (hγNodes r hr))
  have hC₂ : ContinuousOn (fun s => (F₁ (δ.path s))⁻¹) (Icc c d) :=
    (hF₁.comp_continuousOn δ.continuousOn_path).inv₀ (fun s hs =>
      gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E₁ (δ.path s) (hδNodes s hs))
  obtain ⟨B₁,hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hC₁
  obtain ⟨B₂,hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hC₂
  let C₁ := max B₁ 0
  let C₂ := max B₂ 0
  have hC₁₀ : 0 ≤ C₁ := le_max_right _ _
  have hC₂₀ : 0 ≤ C₂ := le_max_right _ _
  have hInv₁ (r : ℝ) (hr : r ∈ Icc a b) : ‖(F₂ (γ.path r))⁻¹‖ ≤ C₁ :=
    (hB₁ r hr).trans (le_max_left _ _)
  have hInv₂ (s : ℝ) (hs : s ∈ Icc c d) : ‖(F₁ (δ.path s))⁻¹‖ ≤ C₂ :=
    (hB₂ s hs).trans (le_max_left _ _)
  let D := (cR-U)⁻¹*(L-cL)⁻¹
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hRight).le)
    (inv_nonneg.mpr (sub_pos.mpr hLeft).le)
  have hPole (z : ℂ) (hz : z.re ∈ Icc L U) (y₁ y₂ : ℝ) :
      ‖((verticalLinePoint cR y₁-z)*(verticalLinePoint cL y₂-z))⁻¹‖ ≤ D := by
    have hR : cR-U ≤ ‖verticalLinePoint cR y₁-z‖ :=
      (sub_le_sub_left hz.2 cR).trans (by simpa only [Complex.sub_re,verticalLinePoint_re] using
        (Complex.re_le_norm (verticalLinePoint cR y₁-z)))
    have hL : L-cL ≤ ‖verticalLinePoint cL y₂-z‖ := by
      have h := (neg_le_abs (verticalLinePoint cL y₂-z).re).trans
        (Complex.abs_re_le_norm (verticalLinePoint cL y₂-z))
      simp only [Complex.sub_re,verticalLinePoint_re] at h
      linarith only [h,hz.1]
    rw [norm_inv,norm_mul,mul_inv]
    exact mul_le_mul (inv_anti₀ (sub_pos.mpr hRight) hR) (inv_anti₀ (sub_pos.mpr hLeft) hL)
      (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (sub_pos.mpr hRight).le)
  have hVγ : Integrable γ.velocity μ₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp γ.intervalIntegrable_velocity
  have hVδ : Integrable δ.velocity μ₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp δ.intervalIntegrable_velocity
  have hZγ : AEStronglyMeasurable γ.path μ₁ :=
    (γ.continuousOn_path.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hZδ : AEStronglyMeasurable δ.path μ₂ :=
    (δ.continuousOn_path.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hFR : Integrable (fun y => F₁ (verticalLinePoint cR y)) := integrable_gaussianInverseHeatIntegrand_vertical _ ht E₁ cR
  have hFL : Integrable (fun y => F₂ (verticalLinePoint cL y)) := integrable_gaussianInverseHeatIntegrand_vertical _ ht E₂ cL
  have hW (c : ℝ) : Continuous (verticalLinePoint c) := by unfold verticalLinePoint;fun_prop
  have hZ₁ : AEMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => γ.path p.1.1) (μ.prod ν) :=
    hZγ.comp_fst.comp_fst.aemeasurable
  have hZ₂ : AEMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => δ.path p.1.2) (μ.prod ν) :=
    hZδ.comp_snd.comp_fst.aemeasurable
  have hW₁ : AEMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => verticalLinePoint cR p.2.1) (μ.prod ν) :=
    (hW cR).aestronglyMeasurable.comp_fst.comp_snd.aemeasurable
  have hW₂ : AEMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => verticalLinePoint cL p.2.2) (μ.prod ν) :=
    (hW cL).aestronglyMeasurable.comp_snd.comp_snd.aemeasurable
  have hKMeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => γ.velocity p.1.1*δ.velocity p.1.2*
      dysonCovarianceGaussianOuterKernel x t E₁ E₂ (verticalLinePoint cR p.2.1)
        (verticalLinePoint cL p.2.2) (γ.path p.1.1) (δ.path p.1.2)) (μ.prod ν) := by
    have hA := hF₁.measurable.comp_aemeasurable hW₁
    have hB := hF₂.measurable.comp_aemeasurable hW₂
    have hC := hF₂.measurable.comp_aemeasurable hZ₁
    have hE := hF₁.measurable.comp_aemeasurable hZ₂
    exact ((hVγ.aestronglyMeasurable.comp_fst.comp_fst.aemeasurable.mul
      hVδ.aestronglyMeasurable.comp_snd.comp_fst.aemeasurable).mul
      (((aemeasurable_const.mul hA).mul hB).mul
        (hC.inv.div ((hW₁.sub hZ₁).mul (hW₂.sub hZ₁))) |>.mul
        (hE.inv.div ((hW₁.sub hZ₂).mul (hW₂.sub hZ₂))))).aestronglyMeasurable
  let C := t^2*C₁*C₂*D^2
  have hDom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => C*
      ((‖γ.velocity p.1.1‖*‖δ.velocity p.1.2‖)*
        (‖F₁ (verticalLinePoint cR p.2.1)‖*‖F₂ (verticalLinePoint cL p.2.2)‖))) (μ.prod ν) :=
    ((hVγ.norm.mul_prod hVδ.norm).mul_prod (hFR.norm.mul_prod hFL.norm)).const_mul C
  apply hDom.mono' hKMeas
  have hOuter : ∀ᵐ p : ℝ × ℝ ∂μ,p ∈ Ioc a b ×ˢ Ioc c d := by
    dsimp only [μ,μ₁,μ₂]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hAE : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂μ.prod ν,p.1 ∈ Ioc a b ×ˢ Ioc c d := by
    exact (Measure.ae_prod_iff_ae_ae (measurable_fst (measurableSet_Ioc.prod measurableSet_Ioc))).mpr
      (hOuter.mono fun p hp => ae_of_all _ fun _ => hp)
  filter_upwards [hAE] with p hp
  have hγ := Ioc_subset_Icc_self hp.1
  have hδ := Ioc_subset_Icc_self hp.2
  have hQ₁ : ‖(F₂ (γ.path p.1.1))⁻¹/
      ((verticalLinePoint cR p.2.1-γ.path p.1.1)*(verticalLinePoint cL p.2.2-γ.path p.1.1))‖ ≤ C₁*D := by
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul (hInv₁ _ hγ) (hPole _ (hγReal _ hγ) _ _) (norm_nonneg _) hC₁₀
  have hQ₂ : ‖(F₁ (δ.path p.1.2))⁻¹/
      ((verticalLinePoint cR p.2.1-δ.path p.1.2)*(verticalLinePoint cL p.2.2-δ.path p.1.2))‖ ≤ C₂*D := by
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul (hInv₂ _ hδ) (hPole _ (hδReal _ hδ) _ _) (norm_nonneg _) hC₂₀
  have hKernel : ‖dysonCovarianceGaussianOuterKernel x t E₁ E₂ (verticalLinePoint cR p.2.1)
        (verticalLinePoint cL p.2.2) (γ.path p.1.1) (δ.path p.1.2)‖ ≤
      C*(‖F₁ (verticalLinePoint cR p.2.1)‖*‖F₂ (verticalLinePoint cL p.2.2)‖) := by
    dsimp only [dysonCovarianceGaussianOuterKernel]
    rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    calc
      _ ≤ t^2*‖F₁ (verticalLinePoint cR p.2.1)‖*‖F₂ (verticalLinePoint cL p.2.2)‖*(C₁*D)*(C₂*D) := by
        gcongr
      _ = _ := by dsimp only [C];ring
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (‖γ.velocity p.1.1‖*‖δ.velocity p.1.2‖)*
        (C*(‖F₁ (verticalLinePoint cR p.2.1)‖*‖F₂ (verticalLinePoint cL p.2.2)‖)) :=
      mul_le_mul_of_nonneg_left hKernel (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring


theorem DysonContourArc.integrable_and_integral_covarianceGaussian_swap
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (δ : DysonContourArc c d)
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E₁ E₂ : ℝ)
    {L U cR cL : ℝ} (hRight : U < cR) (hLeft : cL < L)
    (hγReal : ∀ r ∈ Icc a b,(γ.path r).re ∈ Icc L U)
    (hδReal : ∀ s ∈ Icc c d,(δ.path s).re ∈ Icc L U)
    (hγNodes : ∀ r ∈ Icc a b,∀ i,γ.path r ≠ (x i:ℂ))
    (hδNodes : ∀ s ∈ Icc c d,∀ i,δ.path s ≠ (x i:ℂ)) :
    let K (q : ℝ × ℝ) (z w : ℂ) := dysonCovarianceGaussianOuterKernel x t E₁ E₂
      (verticalLinePoint cR q.1) (verticalLinePoint cL q.2) z w
    Integrable (fun q => γ.integral (fun z => δ.integral (fun w => K q z w))) (volume.prod volume) ∧
    γ.integral (fun z => δ.integral (fun w => ∫ q : ℝ × ℝ,K q z w ∂volume.prod volume))=
      ∫ q : ℝ × ℝ,γ.integral (fun z => δ.integral (fun w => K q z w)) ∂volume.prod volume := by
  intro K
  exact γ.integrable_and_integral_product_measure_swap hab hcd δ (volume.prod volume) K
    (γ.integrable_covarianceGaussian_product hab hcd δ x ht E₁ E₂ hRight hLeft hγReal hδReal hγNodes hδNodes)


end
end AggarwalHuang
