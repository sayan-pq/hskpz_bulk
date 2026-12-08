import AggarwalHuang.DysonAffineNinePieceIntegral
import AggarwalHuang.DysonGraphProductDoubleCapIntegrability
import AggarwalHuang.DysonWholeRadialGraphProductCap

/-! # Physical native graph-product pieces inherit the proved joint cap integrability -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_physical_reflected_cap_radial_product_integrable {n : ℕ} (x : Fin n → ℝ)
    (t a b U h l u : ℝ) (hh : 0 ≤ h) (G₁ G₂ : VerticalGraph)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S)) (e f : Bool)
    (hI : Integrable (dysonRadialVerticalCapKernel x t a b U G₁ G₂ S e f)
      (volume.prod (volume.restrict (Ioc (0:ℝ) h)))) :
    let cap := (VerticalGraph.vertical U).arc 0 h
    let core := c1DysonContourArc S hDiff hDeriv l u
    IntegrableOn (dysonNativeProductKernel (if e then cap.conjugate else cap)
      (if f then core.conjugate else core) (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂))
      (uIcc (0:ℝ) h ×ˢ uIcc l u) (volume.prod volume) := by
  intro cap core
  have hEq : (fun p : ℝ×ℝ => dysonRadialVerticalCapKernel x t a b U G₁ G₂ S e f p.swap)=
      dysonNativeProductKernel (if e then cap.conjugate else cap) (if f then core.conjugate else core)
        (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂) := by
    funext p
    cases e <;> cases f <;> simp only [cap,core,dysonRadialVerticalCapKernel,dysonNativeProductKernel,
      DysonContourArc.conjugate,VerticalGraph.arc,VerticalGraph.vertical,c1DysonContourArc,dysonConjugateIf,
      Bool.false_eq_true,↓reduceIte,Prod.swap] <;> ring
  have hSwap := hI.swap
  change Integrable (fun p : ℝ×ℝ => dysonRadialVerticalCapKernel x t a b U G₁ G₂ S e f p.swap)
    ((volume.restrict (Ioc (0:ℝ) h)).prod volume) at hSwap
  rw [hEq,Measure.restrict_congr_set Ioc_ae_eq_Icc] at hSwap
  have hRestr := hSwap.integrableOn (s := univ ×ˢ uIcc l u)
  rw [IntegrableOn,←Measure.prod_restrict,Measure.restrict_univ] at hRestr
  simpa only [IntegrableOn,Measure.prod_restrict,uIcc_of_le hh] using hRestr

theorem dyson_physical_reflected_cap_product_integrable {n : ℕ} (x : Fin n → ℝ)
    (t a b U₁ U₂ h₁ h₂ : ℝ) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (G₁ G₂ : VerticalGraph) (e f : Bool)
    (hI : Integrable (dysonVerticalCapProductKernel x t a b U₁ U₂ G₁ G₂ e f)
      ((volume.restrict (Ioc (0:ℝ) h₁)).prod (volume.restrict (Ioc (0:ℝ) h₂)))) :
    let cap₁ := (VerticalGraph.vertical U₁).arc 0 h₁
    let cap₂ := (VerticalGraph.vertical U₂).arc 0 h₂
    IntegrableOn (dysonNativeProductKernel (if e then cap₁.conjugate else cap₁)
      (if f then cap₂.conjugate else cap₂) (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂))
      (uIcc (0:ℝ) h₁ ×ˢ uIcc (0:ℝ) h₂) (volume.prod volume) := by
  intro cap₁ cap₂
  have hEq : dysonVerticalCapProductKernel x t a b U₁ U₂ G₁ G₂ e f=
      dysonNativeProductKernel (if e then cap₁.conjugate else cap₁) (if f then cap₂.conjugate else cap₂)
        (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂) := by
    funext p
    cases e <;> cases f <;> rfl
  rw [hEq,Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0:ℝ)) (b := h₁)),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0:ℝ)) (b := h₂))] at hI
  simpa only [IntegrableOn,Measure.prod_restrict,uIcc_of_le hh₁,uIcc_of_le hh₂] using hI


theorem dysonNativeProductKernel_swap_observations {n : ℕ} (x : Fin n → ℝ)
    (t a b : ℝ) (G₁ G₂ : VerticalGraph) {l u L U : ℝ}
    (P : DysonContourArc l u) (Q : DysonContourArc L U) (p : ℝ×ℝ) :
    dysonNativeProductKernel P Q (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂) p=
      dysonNativeProductKernel Q P (dysonGraphTwoPoleOuterKernel x t b a G₂ G₁) p.swap := by
  unfold dysonNativeProductKernel
  dsimp only [Prod.swap]
  rw [dysonGraphTwoPoleOuterKernel_swap_observations]
  ring

theorem dyson_physical_graph_product_integrable_swap {n : ℕ} (x : Fin n → ℝ)
    (t a b : ℝ) (G₁ G₂ : VerticalGraph) {l u L U : ℝ}
    (P : DysonContourArc l u) (Q : DysonContourArc L U)
    (hI : IntegrableOn (dysonNativeProductKernel Q P (dysonGraphTwoPoleOuterKernel x t b a G₂ G₁))
      (uIcc L U ×ˢ uIcc l u) (volume.prod volume)) :
    IntegrableOn (dysonNativeProductKernel P Q (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂))
      (uIcc l u ×ˢ uIcc L U) (volume.prod volume) := by
  have hEq : (dysonNativeProductKernel Q P (dysonGraphTwoPoleOuterKernel x t b a G₂ G₁) ∘ Prod.swap)=
      dysonNativeProductKernel P Q (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂) := by
    funext p
    exact (dysonNativeProductKernel_swap_observations x t a b G₁ G₂ P Q p).symm
  simpa only [hEq] using hI.swap

theorem dyson_physical_reflected_radial_product_integrable {n : ℕ} (x : Fin n → ℝ)
    (t a b l u L U : ℝ) (G₁ G₂ : VerticalGraph) (S T : ℝ → ℂ)
    (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hT : Differentiable ℝ T) (hTD : Continuous (deriv T)) (e f : Bool)
    (hI : Integrable (dysonPositiveRadialProductKernel S T e f (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂))
      (volume.prod volume)) :
    let P := c1DysonContourArc S hS hSD l u
    let Q := c1DysonContourArc T hT hTD L U
    IntegrableOn (dysonNativeProductKernel (if e then P.conjugate else P) (if f then Q.conjugate else Q)
      (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂)) (uIcc l u ×ˢ uIcc L U) (volume.prod volume) := by
  intro P Q
  have hEq : dysonPositiveRadialProductKernel S T e f (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂)=
      dysonNativeProductKernel (if e then P.conjugate else P) (if f then Q.conjugate else Q)
        (dysonGraphTwoPoleOuterKernel x t a b G₁ G₂) := by
    funext p
    cases e <;> cases f <;> rfl
  rw [hEq] at hI
  exact hI.integrableOn

end
end AggarwalHuang
