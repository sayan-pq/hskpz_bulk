import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The reciprocal-depth rectangle contribution to count variance

The depth-separated part of the kernel rectangle factors into two
logarithms. The cutoff remains explicit at both sides of the edge.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem integrableOn_inv_depth {E a b : ℝ} (hb : b < E) :
    IntegrableOn (fun x : ℝ => (E-x)⁻¹) (Ioc a b) volume := by
  have hC : ContinuousOn (fun x : ℝ => (E-x)⁻¹) (Icc a b) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun x hx =>
      (sub_pos.mpr (hx.2.trans_lt hb)).ne'
  exact hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integral_Ioc_inv_depth {E a b : ℝ} (hab : a ≤ b) (hb : b < E) :
    (∫ x in Ioc a b,(E-x)⁻¹)=Real.log ((E-a)/(E-b)) := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) E,
    integral_inv_of_pos (sub_pos.mpr hb) (sub_pos.mpr (hab.trans_lt hb))]

/-- The reciprocal-depth kernel is integrable and has its exact
product-log integral on the truncated edge rectangle. -/
theorem integrable_reciprocalDepthRectangle_and_integral
    {E s δ D C : ℝ} (hδ : 0 < δ) (hδs : δ ≤ E-s) (hsD : E-s ≤ D) :
    let S := Ioc s (E-δ) ×ˢ Ioc (E-D) s
    IntegrableOn (fun p : ℝ×ℝ => C/((E-p.1)*(E-p.2))) S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S,C/((E-p.1)*(E-p.2)) ∂((volume : Measure ℝ).prod volume))=
        C*Real.log ((E-s)/δ)*Real.log (D/(E-s)) := by
  intro S
  have hsE : s < E := by linarith only [hδ,hδs]
  have hFirst : IntegrableOn (fun x : ℝ => (E-x)⁻¹) (Ioc s (E-δ)) volume :=
    integrableOn_inv_depth (by linarith only [hδ])
  have hSecond : IntegrableOn (fun x : ℝ => (E-x)⁻¹) (Ioc (E-D) s) volume :=
    integrableOn_inv_depth hsE
  have hEq (p : ℝ×ℝ) : C/((E-p.1)*(E-p.2))=C*((E-p.1)⁻¹*(E-p.2)⁻¹) := by
    simp only [div_eq_mul_inv,mul_inv]
  constructor
  · dsimp only [S,IntegrableOn]
    rw [← Measure.prod_restrict]
    simpa only [← hEq] using (hFirst.mul_prod hSecond).const_mul C
  · dsimp only [S]
    simp_rw [hEq]
    rw [integral_const_mul,setIntegral_prod_mul (fun x : ℝ => (E-x)⁻¹)
      (fun x : ℝ => (E-x)⁻¹)]
    rw [integral_Ioc_inv_depth (show s ≤ E-δ by linarith only [hδs]) (by linarith only [hδ]),
      integral_Ioc_inv_depth (show E-D ≤ s by linarith only [hsD]) hsE]
    simp only [sub_sub_cancel]
    ring

/-- Any actual kernel-product bound by reciprocal depths gives the
same product-log bound for its rectangle integral. -/
theorem norm_integral_reciprocalDepthRectangle_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ×ℝ → V) {E s δ D C : ℝ} (hδ : 0 < δ)
    (hδs : δ ≤ E-s) (hsD : E-s ≤ D)
    (hBound : ∀ p ∈ Ioc s (E-δ) ×ˢ Ioc (E-D) s,
      ‖F p‖ ≤ C/((E-p.1)*(E-p.2))) :
    ‖∫ p in Ioc s (E-δ) ×ˢ Ioc (E-D) s,F p ∂((volume : Measure ℝ).prod volume)‖ ≤
      C*Real.log ((E-s)/δ)*Real.log (D/(E-s)) := by
  obtain ⟨hI,hEq⟩ := integrable_reciprocalDepthRectangle_and_integral (C := C) hδ hδs hsD
  have hAE : ∀ᵐ p ∂(((volume : Measure ℝ).prod volume).restrict
      (Ioc s (E-δ) ×ˢ Ioc (E-D) s)),‖F p‖ ≤ C/((E-p.1)*(E-p.2)) :=
    (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono hBound
  exact (norm_integral_le_of_norm_le hI hAE).trans_eq hEq

end
end AggarwalHuang
