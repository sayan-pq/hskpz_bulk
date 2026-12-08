import AggarwalHuang.DysonLowDescentSeed
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The lower descent is a strict graph in imaginary height

Its supercritical height mass gives negative imaginary phase velocity
everywhere. The actual branch therefore descends strictly from the saddle
to its real source endpoint.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem im_negative_inv_deriv_finiteDysonPhase_neg_of_mass_gt {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) {w : ℂ} (hw : 0 < w.im)
    (hMass : t⁻¹ < dysonHeightMass x w.re w.im) :
    (-(deriv (finiteDysonPhase t E x) w)⁻¹).im < 0 := by
  have hIm : (deriv (finiteDysonPhase t E x) w).im < 0 := by
    rw [deriv_finiteDysonPhase_eq_phaseGradient_upper x ht E hw]
    unfold finiteDysonPhaseGradient
    rw [im_finiteDysonPhase_gradient_eq_mass_defect]
    exact mul_neg_of_pos_of_neg hw (sub_neg.mpr hMass)
  have hNZ : deriv (finiteDysonPhase t E x) w ≠ 0 := by
    intro he
    rw [he,Complex.zero_im] at hIm
    exact (lt_irrefl 0) hIm
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_neg_of_neg_of_pos hIm (Complex.normSq_pos.mpr hNZ)

theorem strictAnti_dyson_descent_height_of_mass_gt {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hJ : ∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im) :
    StrictAnti (fun q => (W q).im) := by
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let Z := positiveCurveExtension W s
  let y (q : ℝ) := (Z q).im
  have hNeg (q : Ioi (0:ℝ)) : Φ (W q)=Φ s+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hPhase q
  have hY : ContinuousOn y (Ioi 0) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_positiveCurveExtension_Ioi W s)
  have hAnti : StrictAntiOn y (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (0:ℝ)) hY
    intro q hq
    rw [interior_Ioi] at hq
    have h := hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass (σ := -1)
      (by norm_num) W hUpper hNeg hq
    have hD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt q h
    have hDy : HasDerivAt y (-(deriv Φ (Z q))⁻¹).im q := by
      unfold y Φ Z s
      simpa only [Function.comp_def,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,Complex.imCLM_apply] using hD
    rw [hDy.deriv]
    have hNegative := im_negative_inv_deriv_finiteDysonPhase_neg_of_mass_gt x ht (dysonGraphEdge t x u v)
      (hUpper ⟨q,hq⟩) (hJ ⟨q,hq⟩)
    simpa only [Z,positiveCurveExtension_of_pos W s hq] using hNegative
  intro q r hqr
  have h := hAnti q.prop r.prop hqr
  simpa only [y,Z,positiveCurveExtension_of_pos W s q.prop,positiveCurveExtension_of_pos W s r.prop] using h

theorem exists_dyson_global_low_descent_graph_to_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ),(∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s-(q.val:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      (∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im) ∧
      StrictAnti (fun q => (W q).im) ∧
      ∃ i : Fin (m+1),Tendsto W atTop (𝓝 (x i:ℂ)) := by
  intro P s
  obtain ⟨W,hUpper,hPhase,hInj,hEnd,hJ,hNode⟩ :=
    exists_dyson_global_low_descent_to_source x ht hv hMass k hHalf
  exact ⟨W,hUpper,hPhase,hInj,hEnd,hJ,
    strictAnti_dyson_descent_height_of_mass_gt x ht hv hMass W hUpper hPhase hJ,hNode⟩

end
end AggarwalHuang
