import AggarwalHuang.DysonContourArcs
import AggarwalHuang.DysonCircularPhaseResidue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini for a separated Gaussian numerator and a compact contour arc
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval

noncomputable section

private theorem integral_vertical_doublePole_swap_all {a b c M : ℝ} (hab : a≤b)
    (γ : DysonContourArc a b) (hRe : ∀ s∈Icc a b, (γ.path s).re≤M) (hc : M<c)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0<t) (y : ℝ)
    (hNe : ∀ s∈Icc a b, gaussianInverseHeatIntegrand p t y (γ.path s)≠0) :
    let F := gaussianInverseHeatIntegrand p t y
    Integrable (fun q : ℝ => γ.integral (fun z => F ((c:ℂ)+(q:ℂ)*I)*(F z)⁻¹/
      (((c:ℂ)+(q:ℂ)*I)-z)^2)) ∧
    ((∫ q : ℝ, γ.integral (fun z => F ((c:ℂ)+(q:ℂ)*I)*(F z)⁻¹/
      (((c:ℂ)+(q:ℂ)*I)-z)^2)) =
    γ.integral (fun z => (F z)⁻¹*∫ q : ℝ,
      F ((c:ℂ)+(q:ℂ)*I)/(((c:ℂ)+(q:ℂ)*I)-z)^2)) ∧
    IntegrableOn (fun s => γ.velocity s*((F (γ.path s))⁻¹*∫ q : ℝ,
      F ((c:ℂ)+(q:ℂ)*I)/(((c:ℂ)+(q:ℂ)*I)-γ.path s)^2)) (Ioc a b) := by
  intro F
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let W (q : ℝ) := (c:ℂ)+(q:ℂ)*I
  let K (s q : ℝ) := γ.velocity s*(F (W q)*(F (γ.path s))⁻¹/(W q-γ.path s)^2)
  have hFC : Continuous F := (differentiable_gaussianInverseHeatIntegrand p t y).continuous
  have hCompact := isCompact_Icc.image_of_continuousOn γ.continuousOn_path
  have hInv : ContinuousOn (fun z => (F z)⁻¹) (γ.path '' Icc a b) := by
    apply hFC.continuousOn.inv₀
    rintro z ⟨s,hs,rfl⟩
    exact hNe s hs
  obtain ⟨B₀,hB₀⟩ := hCompact.bddAbove_image hInv.norm
  let B := max B₀ 0
  have hB : 0≤B := le_max_right _ _
  have hBoundF (s : ℝ) (hs : s∈Icc a b) : ‖(F (γ.path s))⁻¹‖≤B :=
    (hB₀ (mem_image_of_mem (fun z => ‖(F z)⁻¹‖) (mem_image_of_mem _ hs))).trans (le_max_left _ _)
  have hδ : 0<c-M := sub_pos.mpr hc
  have hSep (s q : ℝ) (hs : s∈Icc a b) : c-M≤‖W q-γ.path s‖ := by
    have hE : (W q-γ.path s).re=c-(γ.path s).re := by
      simp [W,Complex.sub_re,Complex.add_re,Complex.mul_re]
    exact (sub_le_sub_left (hRe s hs) c).trans (hE ▸ Complex.re_le_norm _)
  have hVel : Integrable γ.velocity ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 γ.intervalIntegrable_velocity
  have hFW : Integrable (fun q : ℝ => F (W q)) :=
    integrable_gaussianInverseHeatIntegrand_vertical p ht y c
  have hPath : AEStronglyMeasurable γ.path ν :=
    (γ.continuousOn_path.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hW : Continuous W := by unfold W; fun_prop
  have hMeas : AEStronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2) (ν.prod volume) := by
    have hP : AEMeasurable (fun z : ℝ × ℝ => γ.path z.1) (ν.prod volume) :=
      hPath.comp_fst.aemeasurable
    have hF : AEMeasurable (fun z : ℝ × ℝ => F (W z.2)) (ν.prod volume) :=
      hFW.aestronglyMeasurable.comp_snd.aemeasurable
    have hFV := hFC.measurable.comp_aemeasurable hP
    have hZ : AEMeasurable (fun z : ℝ × ℝ => W z.2) (ν.prod volume) :=
      hW.aestronglyMeasurable.comp_snd.aemeasurable
    exact ((hVel.aestronglyMeasurable.comp_fst.aemeasurable).mul
      ((hF.mul hFV.inv).div ((hZ.sub hP).pow_const 2))).aestronglyMeasurable
  let G (s q : ℝ) := ‖γ.velocity s‖*(‖F (W q)‖*(B/(c-M)^2))
  have hGI : Integrable (fun z : ℝ × ℝ => G z.1 z.2) (ν.prod volume) :=
    hVel.norm.mul_prod (hFW.norm.mul_const (B/(c-M)^2))
  have hKI : Integrable (fun z : ℝ × ℝ => K z.1 z.2) (ν.prod volume) := by
    apply hGI.mono' hMeas
    have hAE : ∀ᵐ z : ℝ × ℝ ∂ν.prod volume, z.1∈Ioc a b := by
      exact (Measure.ae_prod_iff_ae_ae
        ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)) measurableSet_Ioc)).2
          ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => ae_of_all _ fun _ => hs))
    filter_upwards [hAE] with z hz
    obtain ⟨s,q⟩ := z
    change s∈Ioc a b at hz
    unfold K G
    rw [norm_mul,norm_div,norm_mul,norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hNum := mul_le_mul_of_nonneg_left (hBoundF s (Ioc_subset_Icc_self hz)) (norm_nonneg (F (W q)))
    have hRatio := div_le_div₀ (mul_nonneg (norm_nonneg (F (W q))) hB) hNum
      (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le (hSep s q (Ioc_subset_Icc_self hz)) 2)
    exact hRatio.trans_eq (by ring)
  constructor
  · have hI := hKI.integral_prod_right
    simpa only [DysonContourArc.integral,intervalIntegral.integral_of_le hab,K,ν,W] using hI
  have hPull (s : ℝ) : (∫ q : ℝ, K s q)=γ.velocity s*((F (γ.path s))⁻¹*
      ∫ q, F (W q)/(W q-γ.path s)^2) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by unfold K; ring
  constructor
  · unfold DysonContourArc.integral
    simp_rw [intervalIntegral.integral_of_le hab]
    change (∫ q, ∫ s, K s q ∂ν)=(∫ s, γ.velocity s*((F (γ.path s))⁻¹*
      ∫ q, F (W q)/(W q-γ.path s)^2) ∂ν)
    have hSwap : Integrable (fun z : ℝ × ℝ => K z.2 z.1) (volume.prod ν) := hKI.swap
    rw [integral_integral_swap hSwap]
    exact integral_congr_ae (ae_of_all _ hPull)
  · exact hKI.integral_prod_left.congr (ae_of_all _ hPull)

theorem DysonContourArc.integral_vertical_doublePole_swap_and_integrable {a b c M : ℝ} (hab : a≤b)
    (γ : DysonContourArc a b) (hRe : ∀ s∈Icc a b, (γ.path s).re≤M) (hc : M<c)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0<t) (y : ℝ)
    (hNe : ∀ s∈Icc a b, gaussianInverseHeatIntegrand p t y (γ.path s)≠0) :
    let F := gaussianInverseHeatIntegrand p t y
    Integrable (fun q : ℝ => γ.integral (fun z => F ((c:ℂ)+(q:ℂ)*I)*(F z)⁻¹/
      (((c:ℂ)+(q:ℂ)*I)-z)^2)) ∧
    (∫ q : ℝ, γ.integral (fun z => F ((c:ℂ)+(q:ℂ)*I)*(F z)⁻¹/
      (((c:ℂ)+(q:ℂ)*I)-z)^2)) =
    γ.integral (fun z => (F z)⁻¹*∫ q : ℝ,
      F ((c:ℂ)+(q:ℂ)*I)/(((c:ℂ)+(q:ℂ)*I)-z)^2) :=
  ⟨(integral_vertical_doublePole_swap_all hab γ hRe hc p ht y hNe).1,
    (integral_vertical_doublePole_swap_all hab γ hRe hc p ht y hNe).2.1⟩

theorem DysonContourArc.integrableOn_vertical_doublePole_outer {a b c M : ℝ} (hab : a≤b)
    (γ : DysonContourArc a b) (hRe : ∀ s∈Icc a b, (γ.path s).re≤M) (hc : M<c)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0<t) (y : ℝ)
    (hNe : ∀ s∈Icc a b, gaussianInverseHeatIntegrand p t y (γ.path s)≠0) :
    let F := gaussianInverseHeatIntegrand p t y
    IntegrableOn (fun s => γ.velocity s*((F (γ.path s))⁻¹*∫ q : ℝ,
      F ((c:ℂ)+(q:ℂ)*I)/(((c:ℂ)+(q:ℂ)*I)-γ.path s)^2)) (Ioc a b) :=
  (integral_vertical_doublePole_swap_all hab γ hRe hc p ht y hNe).2.2

theorem DysonContourArc.integral_vertical_doublePole_swap {a b c M : ℝ} (hab : a≤b)
    (γ : DysonContourArc a b) (hRe : ∀ s∈Icc a b, (γ.path s).re≤M) (hc : M<c)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0<t) (y : ℝ)
    (hNe : ∀ s∈Icc a b, gaussianInverseHeatIntegrand p t y (γ.path s)≠0) :
    let F := gaussianInverseHeatIntegrand p t y
    (∫ q : ℝ, γ.integral (fun z => F ((c:ℂ)+(q:ℂ)*I)*(F z)⁻¹/
      (((c:ℂ)+(q:ℂ)*I)-z)^2)) =
    γ.integral (fun z => (F z)⁻¹*∫ q : ℝ,
      F ((c:ℂ)+(q:ℂ)*I)/(((c:ℂ)+(q:ℂ)*I)-z)^2) :=
  (γ.integral_vertical_doublePole_swap_and_integrable hab hRe hc p ht y hNe).2

end
end AggarwalHuang
