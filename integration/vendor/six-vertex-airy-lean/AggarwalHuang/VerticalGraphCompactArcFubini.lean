import AggarwalHuang.DysonArcSimplePoleFubini
import AggarwalHuang.VerticalGraphIntegrability
import AggarwalHuang.GaussianGraphRemainderSplit
import AggarwalHuang.ProductSymmetricTruncation

/-! # A bounded vertical graph and a disjoint compact native arc -/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology

noncomputable section

set_option maxHeartbeats 600000

theorem VerticalGraph.exists_inverse_norm_bound_compact_arc {a b : ℝ}
    (G : VerticalGraph) (U : DysonContourArc a b)
    (hAvoid : ∀ r ∈ Icc a b,∀ y : ℝ,G.path y ≠ U.path r) :
    ∃ K : ℝ,1 ≤ K ∧ ∀ r ∈ Icc a b,∀ y : ℝ,‖(G.path y-U.path r)⁻¹‖ ≤ K := by
  obtain ⟨T,hT⟩ := isCompact_Icc.bddAbove_image
    (Complex.continuous_im.comp_continuousOn U.continuousOn_path).abs
  let R : ℝ := max T 0+1
  have hR : 1 ≤ R := by dsimp only [R]; linarith [le_max_right T 0]
  have hIm (r : ℝ) (hr : r ∈ Icc a b) : |(U.path r).im| ≤ R-1 := by
    simpa only [R,add_sub_cancel_right,Function.comp_apply] using
      (hT (mem_image_of_mem _ hr)).trans (le_max_left T 0)
  let f (p : ℝ × ℝ) := ‖(G.path p.2-U.path p.1)⁻¹‖
  have hC : ContinuousOn f (Icc a b ×ˢ Icc (-R) R) := by
    apply ContinuousOn.norm
    apply ContinuousOn.inv₀
    · exact (G.continuous_path.comp_continuousOn continuous_snd.continuousOn).sub
        (U.continuousOn_path.comp continuous_fst.continuousOn (fun p hp => hp.1))
    · intro p hp
      exact sub_ne_zero.mpr (hAvoid p.1 hp.1 p.2)
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hC
  refine ⟨max K 1,le_max_right _ _,fun r hr y => ?_⟩
  by_cases hy : y ∈ Icc (-R) R
  · have hPair : (r,y) ∈ Icc a b ×ˢ Icc (-R) R := ⟨hr,hy⟩
    exact (hK (mem_image_of_mem f hPair)).trans (le_max_left _ _)
  · have hY : R < |y| := by
      rw [←not_le,abs_le]
      exact hy
    have hDiff : 1 ≤ |y-(U.path r).im| := by
      have hTri := abs_sub_abs_le_abs_sub y (U.path r).im
      linarith [hIm r hr]
    have hN : 1 ≤ ‖G.path y-U.path r‖ := hDiff.trans (by
      simpa only [Complex.sub_im,G.im_path] using Complex.abs_im_le_norm (G.path y-U.path r))
    rw [norm_inv]
    exact (inv_le_one_of_one_le₀ hN).trans (le_max_right _ _)

theorem VerticalGraph.integrable_arc_simplePole_product {a b : ℝ} (hab : a ≤ b)
    (G : VerticalGraph) (U : DysonContourArc a b)
    (hAvoid : ∀ r ∈ Icc a b,∀ y : ℝ,G.path y ≠ U.path r)
    (N : ℝ → ℂ) (hN : Integrable N) (Q : ℂ → ℂ)
    (hQ : ContinuousOn Q (U.path '' Icc a b)) :
    Integrable (fun p : ℝ × ℝ => U.velocity p.1*
      (Q (U.path p.1)*N p.2/(G.path p.2-U.path p.1)))
        (((volume : Measure ℝ).restrict (Ioc a b)).prod volume) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  obtain ⟨K,hK,hInv⟩ := G.exists_inverse_norm_bound_compact_arc U hAvoid
  obtain ⟨B₀,hB₀⟩ := (isCompact_Icc.image_of_continuousOn U.continuousOn_path).bddAbove_image hQ.norm
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBoundQ (r : ℝ) (hr : r ∈ Icc a b) : ‖Q (U.path r)‖ ≤ B :=
    (hB₀ (mem_image_of_mem _ (mem_image_of_mem _ hr))).trans (le_max_left _ _)
  have hVel : Integrable U.velocity ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp U.intervalIntegrable_velocity
  have hPath : AEStronglyMeasurable U.path ν :=
    (U.continuousOn_path.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hQPath : AEStronglyMeasurable (fun r => Q (U.path r)) ν :=
    ((hQ.comp U.continuousOn_path (mapsTo_image _ _)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hMeas : AEStronglyMeasurable (fun p : ℝ × ℝ => U.velocity p.1*
      (Q (U.path p.1)*N p.2/(G.path p.2-U.path p.1))) (ν.prod volume) := by
    exact (hVel.aestronglyMeasurable.comp_fst.aemeasurable.mul
      ((hQPath.comp_fst.aemeasurable.mul hN.aestronglyMeasurable.comp_snd.aemeasurable).div
        (G.continuous_path.aestronglyMeasurable.comp_snd.aemeasurable.sub
          hPath.comp_fst.aemeasurable))).aestronglyMeasurable
  have hDom : Integrable (fun p : ℝ × ℝ => ‖U.velocity p.1‖*(‖N p.2‖*(B*K))) (ν.prod volume) :=
    hVel.norm.mul_prod (hN.norm.mul_const (B*K))
  apply hDom.mono' hMeas
  have hAE : ∀ᵐ p : ℝ × ℝ ∂ν.prod volume,p.1 ∈ Ioc a b := by
    exact (Measure.ae_prod_iff_ae_ae
      ((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)) measurableSet_Ioc)).mpr
        ((ae_restrict_mem measurableSet_Ioc).mono (fun r hr => ae_of_all _ fun _ => hr))
  filter_upwards [hAE] with p hp
  rw [div_eq_mul_inv,norm_mul,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h1 := mul_le_mul (hBoundQ p.1 (Ioc_subset_Icc_self hp)) (le_refl ‖N p.2‖)
    (norm_nonneg _) hB
  have h2 := mul_le_mul h1 (hInv p.1 (Ioc_subset_Icc_self hp) p.2)
    (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))
  exact h2.trans_eq (by ring)


theorem VerticalGraph.integral_arc_simplePole_swap_all {a b : ℝ} (hab : a ≤ b)
    (G : VerticalGraph) (U : DysonContourArc a b)
    (hAvoid : ∀ r ∈ Icc a b,∀ y : ℝ,G.path y ≠ U.path r)
    (N : ℝ → ℂ) (hN : Integrable N) (Q : ℂ → ℂ)
    (hQ : ContinuousOn Q (U.path '' Icc a b)) :
    IntervalIntegrable (fun r => U.velocity r*(Q (U.path r)*
      ∫ y,N y/(G.path y-U.path r))) volume a b ∧
    U.integral (fun z => Q z*∫ y,N y/(G.path y-z))=
      ∫ y,U.integral (fun z => Q z*N y/(G.path y-z)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let K (p : ℝ × ℝ) := U.velocity p.1*(Q (U.path p.1)*N p.2/(G.path p.2-U.path p.1))
  have hKI : Integrable K (ν.prod volume) :=
    G.integrable_arc_simplePole_product hab U hAvoid N hN Q hQ
  have hPull (r : ℝ) : (∫ y,K (r,y))=U.velocity r*(Q (U.path r)*
      ∫ y,N y/(G.path y-U.path r)) := by
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [K];ring
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hKI.integral_prod_left.congr (ae_of_all _ hPull)),?_⟩
  unfold DysonContourArc.integral
  simp_rw [intervalIntegral.integral_of_le hab]
  change (∫ r,U.velocity r*(Q (U.path r)*∫ y,N y/(G.path y-U.path r)) ∂ν)=
    ∫ y,∫ r,K (r,y) ∂ν
  rw [←integral_integral_swap hKI]
  exact integral_congr_ae (ae_of_all _ fun r => (hPull r).symm)

theorem VerticalGraph.integrable_gaussian_deriv (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    Integrable (fun y => G.velocity y*deriv (gaussianInverseHeatIntegrand p t E) (G.path y)) := by
  have hz : (G.path ((B+1:ℝ):ℂ).im).re ≠ ((B+1:ℝ):ℂ).re := by
    intro he
    have h := hB ((B+1:ℝ):ℂ).im
    simp only [Complex.ofReal_im,Complex.ofReal_re] at he h
    rw [he] at h
    linarith [le_abs_self (B+1)]
  rw [deriv_gaussianInverseHeatIntegrand_eq p ht E]
  simpa only [pow_zero,div_one] using
    G.integrable_gaussian_div_pole hB hVel hM (gaussianInverseHeatDerivativePolynomial p t E)
      ht E ((B+1:ℝ):ℂ) hz 0


theorem VerticalGraph.tendsto_arc_simplePole_truncation {a b : ℝ} (hab : a ≤ b)
    (G : VerticalGraph) (U : DysonContourArc a b)
    (hAvoid : ∀ r ∈ Icc a b,∀ y : ℝ,G.path y ≠ U.path r)
    (N : ℝ → ℂ) (hN : Integrable N) (Q : ℂ → ℂ)
    (hQ : ContinuousOn Q (U.path '' Icc a b)) :
    Tendsto (fun R : ℝ => U.integral (fun z => Q z*∫ y in Ioc (-R) R,N y/(G.path y-z)))
      atTop (𝓝 (U.integral (fun z => Q z*∫ y,N y/(G.path y-z)))) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let K (p : ℝ × ℝ) := U.velocity p.1*(Q (U.path p.1)*N p.2/(G.path p.2-U.path p.1))
  have hKI : Integrable K (ν.prod volume) :=
    G.integrable_arc_simplePole_product hab U hAvoid N hN Q hQ
  have hPull (r : ℝ) (μ : Measure ℝ) : (∫ y,K (r,y) ∂μ)=
      U.velocity r*(Q (U.path r)*∫ y,N y/(G.path y-U.path r) ∂μ) := by
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [K];ring
  have hFull : (∫ r,∫ y,K (r,y) ∂volume ∂ν)=
      U.integral (fun z => Q z*∫ y,N y/(G.path y-z)) := by
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (ae_of_all _ fun r => hPull r volume)
  have hFinite (R : ℝ) : (∫ r,∫ y in Ioc (-R) R,K (r,y) ∂volume ∂ν)=
      U.integral (fun z => Q z*∫ y in Ioc (-R) R,N y/(G.path y-z)) := by
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (ae_of_all _ fun r => hPull r (volume.restrict (Ioc (-R) R)))
  have hLimit := tendsto_integral_integral_symmetric_truncation hKI
  rw [hFull] at hLimit
  exact hLimit.congr' (Eventually.of_forall hFinite)

end
end AggarwalHuang
