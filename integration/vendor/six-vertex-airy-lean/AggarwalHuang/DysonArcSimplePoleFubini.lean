import AggarwalHuang.DysonContourArcs
import AggarwalHuang.VerticalGraphEntire
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini for a separated simple pole on a vertical line and a compact contour arc
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval

noncomputable section

theorem DysonContourArc.integral_vertical_simplePole_swap_all {a b c M : ℝ} (hab : a ≤ b)
    (γ : DysonContourArc a b) (hRe : ∀ s ∈ Icc a b, (γ.path s).re ≤ M) (hc : M < c)
    (F G : ℂ → ℂ) (hG : ContinuousOn G (γ.path '' Icc a b))
    (hF : Integrable (fun q : ℝ => F (verticalLinePoint c q))) :
    Integrable (fun q : ℝ => γ.integral (fun z => F (verticalLinePoint c q)*G z/(verticalLinePoint c q-z))) ∧
    ((∫ q : ℝ, γ.integral (fun z => F (verticalLinePoint c q)*G z/(verticalLinePoint c q-z))) =
      γ.integral (fun z => G z*∫ q : ℝ, F (verticalLinePoint c q)/(verticalLinePoint c q-z))) ∧
    IntegrableOn (fun s => γ.velocity s*(G (γ.path s)*∫ q : ℝ,
      F (verticalLinePoint c q)/(verticalLinePoint c q-γ.path s))) (Ioc a b) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let W := verticalLinePoint c
  let K (s q : ℝ) := γ.velocity s*(F (W q)*G (γ.path s)/(W q-γ.path s))
  have hCompact := isCompact_Icc.image_of_continuousOn γ.continuousOn_path
  obtain ⟨B₀,hB₀⟩ := hCompact.bddAbove_image hG.norm
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBoundG (s : ℝ) (hs : s ∈ Icc a b) : ‖G (γ.path s)‖ ≤ B :=
    (hB₀ (mem_image_of_mem (fun z => ‖G z‖) (mem_image_of_mem _ hs))).trans (le_max_left _ _)
  have hδ : 0 < c-M := sub_pos.mpr hc
  have hSep (s q : ℝ) (hs : s ∈ Icc a b) : c-M ≤ ‖W q-γ.path s‖ := by
    have he : (W q-γ.path s).re = c-(γ.path s).re := by simp [W,Complex.sub_re]
    exact (sub_le_sub_left (hRe s hs) c).trans (he ▸ Complex.re_le_norm _)
  have hVel : Integrable γ.velocity ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp γ.intervalIntegrable_velocity
  have hPath : AEStronglyMeasurable γ.path ν :=
    (γ.continuousOn_path.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hGPath : AEStronglyMeasurable (fun s => G (γ.path s)) ν :=
    ((hG.comp γ.continuousOn_path (mapsTo_image _ _)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hW : Continuous W := by
    change Continuous (fun q : ℝ => (c:ℂ)+(q:ℂ)*I)
    fun_prop
  have hMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2) (ν.prod volume) := by
    have hP : AEMeasurable (fun p : ℝ × ℝ => γ.path p.1) (ν.prod volume) := hPath.comp_fst.aemeasurable
    have hFW : AEMeasurable (fun p : ℝ × ℝ => F (W p.2)) (ν.prod volume) := hF.aestronglyMeasurable.comp_snd.aemeasurable
    have hGW : AEMeasurable (fun p : ℝ × ℝ => G (γ.path p.1)) (ν.prod volume) := hGPath.comp_fst.aemeasurable
    have hZ : AEMeasurable (fun p : ℝ × ℝ => W p.2) (ν.prod volume) := hW.aestronglyMeasurable.comp_snd.aemeasurable
    exact (hVel.aestronglyMeasurable.comp_fst.aemeasurable.mul ((hFW.mul hGW).div (hZ.sub hP))).aestronglyMeasurable
  let D (s q : ℝ) := ‖γ.velocity s‖*(‖F (W q)‖*(B/(c-M)))
  have hDI : Integrable (fun p : ℝ × ℝ => D p.1 p.2) (ν.prod volume) :=
    hVel.norm.mul_prod (hF.norm.mul_const (B/(c-M)))
  have hKI : Integrable (fun p : ℝ × ℝ => K p.1 p.2) (ν.prod volume) := by
    apply hDI.mono' hMeas
    have hAE : ∀ᵐ p : ℝ × ℝ ∂ν.prod volume, p.1 ∈ Ioc a b := by
      exact (Measure.ae_prod_iff_ae_ae
        ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)) measurableSet_Ioc)).mpr
          ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => ae_of_all _ fun _ => hs))
    filter_upwards [hAE] with p hp
    obtain ⟨s,q⟩ := p
    change s ∈ Ioc a b at hp
    dsimp only [K,D]
    rw [norm_mul,norm_div,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hNum := mul_le_mul_of_nonneg_left (hBoundG s (Ioc_subset_Icc_self hp)) (norm_nonneg (F (W q)))
    have hRatio := div_le_div₀ (mul_nonneg (norm_nonneg (F (W q))) hB) hNum hδ
      (hSep s q (Ioc_subset_Icc_self hp))
    exact hRatio.trans_eq (by ring)
  have hPull (s : ℝ) : (∫ q : ℝ, K s q) = γ.velocity s*(G (γ.path s)*
      ∫ q : ℝ, F (W q)/(W q-γ.path s)) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by dsimp only [K]; ring
  refine ⟨?_,?_,?_⟩
  · have h := hKI.integral_prod_right
    simpa only [DysonContourArc.integral,intervalIntegral.integral_of_le hab,K,ν,W] using h
  · unfold DysonContourArc.integral
    simp_rw [intervalIntegral.integral_of_le hab]
    change (∫ q, ∫ s, K s q ∂ν) = (∫ s, γ.velocity s*(G (γ.path s)*∫ q, F (W q)/(W q-γ.path s)) ∂ν)
    have hSwap : Integrable (fun p : ℝ × ℝ => K p.2 p.1) (volume.prod ν) := hKI.swap
    rw [integral_integral_swap hSwap]
    exact integral_congr_ae (ae_of_all _ hPull)
  · exact hKI.integral_prod_left.congr (ae_of_all _ hPull)

end
end AggarwalHuang
