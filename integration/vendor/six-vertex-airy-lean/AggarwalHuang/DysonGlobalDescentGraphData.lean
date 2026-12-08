import AggarwalHuang.DysonGlobalDescentInfinity
import AggarwalHuang.DysonDescentMassDefect
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Strictly increasing imaginary coordinate on the constructed high descent -/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dyson_descent_mass_lt_of_im_atTop {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop) :
    ∀ q,dysonHeightMass x (W q).re (W q).im < t⁻¹ := by
  obtain ⟨q₀,hq₀⟩ := (hHeight.eventually_gt_atTop (Real.sqrt (((m+1:ℕ):ℝ)*t))).exists
  have hSquare : ((m+1:ℕ):ℝ)*t < (W q₀).im^2 := by
    have hNN := mul_nonneg (Nat.cast_nonneg (m+1)) ht.le
    have hS := Real.sq_sqrt hNN
    have hSNN := Real.sqrt_nonneg (((m+1:ℕ):ℝ)*t)
    nlinarith only [hS,hSNN,hq₀]
  have hV : 0 < (W q₀).im^2 := sq_pos_of_pos (hUpper q₀)
  have hJ : dysonHeightMass x (W q₀).re (W q₀).im ≤ ((m+1:ℕ):ℝ)/(W q₀).im^2 :=
    (le_div_iff₀ hV).mpr (dysonHeightMass_mul_height_sq_le_count x (W q₀).re (hUpper q₀))
  have hSeed : dysonHeightMass x (W q₀).re (W q₀).im < t⁻¹ := hJ.trans_lt (by
    rw [←one_div]
    exact (div_lt_div_iff₀ hV ht).mpr (by simpa only [one_mul] using hSquare))
  exact dyson_descent_mass_lt_of_seed x ht hv hMass W hUpper hPhase q₀ hSeed

theorem strictMono_dyson_descent_height_of_im_atTop {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (W : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hHeight : Tendsto (fun q => (W q).im) atTop atTop) :
    StrictMono (fun q => (W q).im) := by
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let Z := positiveCurveExtension W s
  let y (q : ℝ) := (Z q).im
  have hNeg (q : Ioi (0:ℝ)) : Φ (W q)=Φ s+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hPhase q
  have hJ := dyson_descent_mass_lt_of_im_atTop x ht hv hMass W hUpper hPhase hHeight
  have hY : ContinuousOn y (Ioi 0) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_positiveCurveExtension_Ioi W s)
  have hMono : StrictMonoOn y (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ)) hY
    intro q hq
    rw [interior_Ioi] at hq
    have h := hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass (σ := -1)
      (by norm_num) W hUpper hNeg hq
    have hD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt q h
    have hDy : HasDerivAt y (-(deriv Φ (Z q))⁻¹).im q := by
      unfold y Φ Z s
      simpa only [Function.comp_def,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,Complex.imCLM_apply] using hD
    rw [hDy.deriv]
    have hPos := im_negative_inv_deriv_finiteDysonPhase_pos_of_mass_lt x ht (dysonGraphEdge t x u v)
      (hUpper ⟨q,hq⟩) (hJ ⟨q,hq⟩)
    simpa only [Z,positiveCurveExtension_of_pos W s hq] using hPos
  intro q r hqr
  have h := hMono q.prop r.prop hqr
  simpa only [y,Z,positiveCurveExtension_of_pos W s q.prop,positiveCurveExtension_of_pos W s r.prop] using h

end
end AggarwalHuang
