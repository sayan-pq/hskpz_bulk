import AggarwalHuang.DysonCovarianceCrossNativeReflection
import AggarwalHuang.DysonFiniteCrossCoefficient

/-! # Recovering the finite right cross integral from its reflected left integral -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem DysonContourArc.negConj_swapped_product_transport_inverse {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (hab : a ≤ b) (hcd : c ≤ d)
    (K L : ℂ → ℂ → ℂ)
    (hReflection : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,
      L (-conj (V.path r)) (-conj (U.path q))=conj (K (U.path q) (V.path r)))
    (hMirror : Integrable (dysonNativeProductKernel V.negConj U.negConj L)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b)))) :
    Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) ∧
    U.integral (fun z => V.integral (K z))=
      conj (V.negConj.integral (fun v => U.negConj.integral (L v))) := by
  have hAE : dysonNativeProductKernel U V K =ᵐ[
      (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))]
      (fun p => conj (dysonNativeProductKernel V.negConj U.negConj L p.swap)) := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp only [dysonNativeProductKernel,Prod.swap]
    rw [V.negConj_path,U.negConj_path,V.negConj_velocity,U.negConj_velocity,
      hReflection p.1 ⟨hp.1.1.le,hp.1.2⟩ p.2 ⟨hp.2.1.le,hp.2.2⟩]
    simp only [map_mul,map_neg,Complex.conj_conj]
    ring
  have hI : Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hMirror.swap).congr hAE.symm
  refine ⟨hI,?_⟩
  have hForward := (U.negConj_swapped_product_transport V hab hcd K L hReflection hI).2
  have h := congrArg conj hForward
  simpa only [Complex.conj_conj] using h.symm

theorem dysonCovarianceResidueGraphCross_native_of_mirrored_integrable
    {n : ℕ} {l₁ u₁ l₂ u₂ : ℝ}
    (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂)
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR : ℝ)
    (hAU : ∀ q ∈ Icc l₁ u₁,(GA.path (U.path q).im).re ≠ (U.path q).re)
    (hAV : ∀ r ∈ Icc l₂ u₂,(GA.path (V.path r).im).re ≠ (V.path r).re)
    (hRU : ∀ q ∈ Icc l₁ u₁,cR ≠ (U.path q).re)
    (hRV : ∀ r ∈ Icc l₂ u₂,cR ≠ (V.path r).re)
    (hMirror : Integrable (dysonNativeProductKernel V.negConj U.negConj
      (dysonCovarianceGraphResidueCrossOuterKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR)))
      ((volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁)))) :
    Integrable (dysonNativeProductKernel U V
      (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) ∧
    U.integral (fun z => V.integral (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR z))=
      conj (V.negConj.integral (fun v => U.negConj.integral
        (dysonCovarianceGraphResidueCrossOuterKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR) v))) := by
  apply U.negConj_swapped_product_transport_inverse V hU hV _ _ _ hMirror
  intro q hq r hr
  exact dysonCovarianceGraphResidueCrossOuterKernel_neg_conj_source x GA GB t a b cR
    (U.path q) (V.path r) (hAU q hq) (hAV r hr) (hRU q hq) (hRV r hr)

theorem DysonContourArc.four_reflected_negConj_swapped_product_transport_inverse
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d) (K L : ℂ → ℂ → ℂ)
    (hReflection : ∀ e f : Bool,∀ q ∈ Icc a b,∀ r ∈ Icc c d,
      L (-conj ((if f then V.conjugate else V).path r))
        (-conj ((if e then U.conjugate else U).path q))=
        conj (K ((if e then U.conjugate else U).path q) ((if f then V.conjugate else V).path r)))
    (hMirror : ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then V.negConj.conjugate else V.negConj)
        (if f then U.negConj.conjugate else U.negConj) L)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b)))) :
    (∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) ∧
    nativeFourReflectedDoubleIntegral U V K=
      conj (nativeFourReflectedDoubleIntegral V.negConj U.negConj L) := by
  have hMirrored (e f : Bool) : Integrable
      (dysonNativeProductKernel (if f then V.conjugate else V).negConj
        (if e then U.conjugate else U).negConj L)
      ((volume.restrict (Ioc c d)).prod (volume.restrict (Ioc a b))) := by
    have h := hMirror f e
    cases e <;> cases f <;>
      simpa only [Bool.false_eq_true,if_false,if_true,dysonNativeProductKernel,
        DysonContourArc.conjugate,DysonContourArc.negConj,map_neg,Complex.conj_conj] using h
  have hAll (e f : Bool) :=
    (if e then U.conjugate else U).negConj_swapped_product_transport_inverse
      (if f then V.conjugate else V) hab hcd K L (hReflection e f) (hMirrored e f)
  have hEq (e f : Bool) :
      (if e then U.conjugate else U).integral (fun z => (if f then V.conjugate else V).integral (K z))=
        conj ((if f then V.negConj.conjugate else V.negConj).integral
          (fun v => (if e then U.negConj.conjugate else U.negConj).integral (L v))) := by
    have h := (hAll e f).2
    cases e <;> cases f <;>
      simpa only [Bool.false_eq_true,if_false,if_true,DysonContourArc.integral,
        DysonContourArc.conjugate,DysonContourArc.negConj,map_neg,Complex.conj_conj] using h
  refine ⟨fun e f => (hAll e f).1,?_⟩
  have h00 := hEq false false
  have h01 := hEq false true
  have h10 := hEq true false
  have h11 := hEq true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [h00,h01,h10,h11]
  simp only [map_add,map_sub]
  ring

theorem dysonCovarianceResidueGraphCross_four_reflected_native_of_mirrored_integrable
    {n : ℕ} {l₁ u₁ l₂ u₂ : ℝ}
    (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂)
    (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂)
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b cR : ℝ)
    (hReflectA : ∀ y,GA.path (-y)=conj (GA.path y))
    (hAU : ∀ q ∈ Icc l₁ u₁,(GA.path (U.path q).im).re ≠ (U.path q).re)
    (hAV : ∀ r ∈ Icc l₂ u₂,(GA.path (V.path r).im).re ≠ (V.path r).re)
    (hRU : ∀ q ∈ Icc l₁ u₁,cR ≠ (U.path q).re)
    (hRV : ∀ r ∈ Icc l₂ u₂,cR ≠ (V.path r).re)
    (hMirror : ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then V.negConj.conjugate else V.negConj)
        (if f then U.negConj.conjugate else U.negConj)
        (dysonCovarianceGraphResidueCrossOuterKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR)))
      ((volume.restrict (Ioc l₂ u₂)).prod (volume.restrict (Ioc l₁ u₁)))) :
    (∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V)
        (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR))
      ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) ∧
    nativeFourReflectedDoubleIntegral U V (dysonCovarianceResidueGraphCrossOuterKernel x GA GB t a b cR)=
      conj (nativeFourReflectedDoubleIntegral V.negConj U.negConj
        (dysonCovarianceGraphResidueCrossOuterKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR))) := by
  apply U.four_reflected_negConj_swapped_product_transport_inverse V hU hV _ _ _ hMirror
  intro e f q hq r hr
  have hSepConj (z : ℂ) (h : (GA.path z.im).re ≠ z.re) :
      (GA.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,hReflectA,Complex.conj_re] using h
  apply dysonCovarianceGraphResidueCrossOuterKernel_neg_conj_source x GA GB t a b cR
    ((if e then U.conjugate else U).path q) ((if f then V.conjugate else V).path r)
  · cases e
    · exact hAU q hq
    · exact hSepConj _ (hAU q hq)
  · cases f
    · exact hAV r hr
    · exact hSepConj _ (hAV r hr)
  · cases e <;> exact hRU q hq
  · cases f <;> exact hRV r hr

end
end AggarwalHuang
