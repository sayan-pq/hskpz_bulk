import AggarwalHuang.DysonSourceOriginalMixedResidueBounds
import AggarwalHuang.DysonNativeNinePieceIntegral
import AggarwalHuang.DysonNormalizedResidueKernelArms
import AggarwalHuang.ProductSetIntegralSwap

/-! # The proved original mixed cells are the genuine native far/core blocks -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonContourArc.double_integral_eq_Icc_product
    {a b c d : ℝ} (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (K : ℂ → ℂ → ℂ)
    (hI : IntegrableOn (dysonNativeProductKernel γ η K) (Icc a b ×ˢ Icc c d) (volume.prod volume)) :
    γ.integral (fun z => η.integral (K z))=
      ∫ p in Icc a b ×ˢ Icc c d,dysonNativeProductKernel γ η K p ∂volume.prod volume := by
  have hIoc : Integrable (dysonNativeProductKernel γ η K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    simpa only [IntegrableOn,restrict_Ioc_eq_restrict_Icc,Measure.prod_restrict] using hI
  have h := γ.double_integral_eq_product η hab hcd K hIoc
  simpa only [restrict_Ioc_eq_restrict_Icc,Measure.prod_restrict] using h

theorem dyson_original_first_mixed_bound_native_blocks {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR cL : ℝ)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    {R P α β : ℝ} (hR : 0 ≤ R) (hab : α ≤ β) (γ : DysonContourArc α β)
    (hCell : dysonOriginalFirstMixedResidueCellBound x GA GB t a b cR cL S R P γ) :
    let M := c1DysonContourArc S hS hSD (-R) R
    let K := dysonNormalizedFullResidueKernel x GA GB t a b cR cL
    (∀ e : Bool,IntegrableOn (dysonNativeProductKernel γ (if e then M.conjugate else M) K)
      (Icc α β ×ˢ Icc (-R) R) (volume.prod volume)) ∧
    |(γ.integral (fun z => M.integral (K z))-
      γ.integral (fun z => M.conjugate.integral (K z))).re| ≤ 100000000000000000*(Real.log P)^4 := by
  intro M K
  let B := Icc α β ×ˢ Icc (-R) R
  let E := Icc (-R) R ×ˢ Icc α β
  let F (e : Bool) := dysonNativeProductKernel γ (if e then M.conjugate else M) K
  obtain ⟨hI,hB⟩ := hCell
  have hSet : Prod.swap ⁻¹' B=E := by
    ext p
    change (p.2 ∈ Icc α β ∧ p.1 ∈ Icc (-R) R) ↔ (p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc α β)
    exact and_comm
  have hF (e : Bool) : (fun p : ℝ × ℝ => F e p.swap)=
      dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL S (deriv S) γ.path γ.velocity e := by
    funext p
    cases e <;> simp only [F,M,K,dysonNativeProductKernel,c1DysonContourArc,DysonContourArc.conjugate,
      dysonMixedResidueFirstNativeKernel,poleStripReflection,Bool.false_eq_true,if_false,if_true,Prod.swap] <;> ring
  have hFinal (e : Bool) : IntegrableOn (F e) B (volume.prod volume) := by
    have hSource : IntegrableOn (fun p => F e p.swap) (Prod.swap ⁻¹' B) (volume.prod volume) := by
      rw [hSet,hF]
      exact hI e
    exact (integrableOn_swap_and_integral_norm_eq (measurableSet_Icc.prod measurableSet_Icc) (F e) hSource).1
  refine ⟨hFinal,?_⟩
  rw [γ.double_integral_eq_Icc_product M hab (by linarith only [hR]) K (hFinal false),
    γ.double_integral_eq_Icc_product M.conjugate hab (by linarith only [hR]) K (hFinal true)]
  change |((∫ p in B,F false p ∂volume.prod volume)-(∫ p in B,F true p ∂volume.prod volume)).re| ≤ _
  rw [←integral_sub (hFinal false) (hFinal true)]
  have hSwap : (∫ p in B,F false p-F true p ∂volume.prod volume)=
      ∫ p in E,dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL S (deriv S) γ.path γ.velocity false p-
        dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL S (deriv S) γ.path γ.velocity true p
        ∂volume.prod volume := by
    rw [←Measure.prod_restrict,←Measure.prod_restrict]
    rw [←integral_prod_swap]
    apply integral_congr_ae
    exact ae_of_all _ fun p => congrArg₂ (fun z w : ℂ => z-w) (congrFun (hF false) p) (congrFun (hF true) p)
  rw [hSwap]
  exact hB

theorem dyson_original_second_mixed_bound_native_blocks {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re) (t a b cR cL : ℝ)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    {R P α β : ℝ} (hR : 0 ≤ R) (hab : α ≤ β) (γ : DysonContourArc α β)
    (hCell : dysonOriginalSecondMixedResidueCellBound x GA GB t a b cR cL S R P γ) :
    let M := c1DysonContourArc S hS hSD (-R) R
    let K := dysonNormalizedFullResidueKernel x GA GB t a b cR cL
    (∀ e : Bool,IntegrableOn (dysonNativeProductKernel M (if e then γ.conjugate else γ) K)
      (Icc (-R) R ×ˢ Icc α β) (volume.prod volume)) ∧
    |(M.integral (fun z => γ.integral (K z))-
      M.integral (fun z => γ.conjugate.integral (K z))).re| ≤ 100000000000000000*(Real.log P)^4 := by
  intro M K
  let E := Icc (-R) R ×ˢ Icc α β
  let F (e : Bool) := dysonNativeProductKernel M (if e then γ.conjugate else γ) K
  let G (e : Bool) := dysonMixedResidueSecondNativeKernel x GA GB t a b cR cL S (deriv S) γ.path γ.velocity e
  obtain ⟨hI,hB⟩ := hCell
  have hF₀ : F false=G false := by
    funext p
    simp only [F,G,M,K,dysonNativeProductKernel,c1DysonContourArc,dysonMixedResidueSecondNativeKernel,poleStripReflection,
      Bool.false_eq_true,if_false]
  have hF₁ : F true=fun p => conj (G true p) := by
    funext p
    have h := dysonNormalizedFullResidueKernel_conj x GA GB hEvenA hEvenB t a b cR cL (conj (S p.1)) (γ.path p.2)
    simp only [Complex.conj_conj] at h
    simp only [F,G,M,K,dysonNativeProductKernel,c1DysonContourArc,DysonContourArc.conjugate,
      dysonMixedResidueSecondNativeKernel,poleStripReflection,if_true]
    rw [h]
    simp only [map_mul,Complex.conj_conj]
  have hFinal (e : Bool) : IntegrableOn (F e) E (volume.prod volume) := by
    cases e
    · rw [hF₀]
      exact hI false
    · rw [hF₁]
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hI true)
  refine ⟨hFinal,?_⟩
  rw [M.double_integral_eq_Icc_product γ (by linarith only [hR]) hab K (hFinal false),
    M.double_integral_eq_Icc_product γ.conjugate (by linarith only [hR]) hab K (hFinal true)]
  change |((∫ p in E,F false p ∂volume.prod volume)-(∫ p in E,F true p ∂volume.prod volume)).re| ≤ _
  rw [hF₀,hF₁,integral_conj]
  simp only [Complex.sub_re,Complex.conj_re]
  have h := hB
  rw [integral_sub (hI false) (hI true)] at h
  exact h

end
end AggarwalHuang
