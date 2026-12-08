import AggarwalHuang.DysonVerticalCapContinuity
import AggarwalHuang.DysonVerticalAscentCountCap

/-!
# Integrating the actual ascent cap against a vertical count numerator
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 900000

theorem integrable_and_norm_integral_dyson_vertical_cap_outer_le {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E U A c : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|)
    {h : ℝ} (hh : 0 < h) (hSeparate : U ≠ c) {G : ℝ → ℂ} (hG : Integrable G) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    let cap (y : ℝ) := ((VerticalGraph.vertical U).arc 0 h).integral
      (fun z => (F z)⁻¹/(verticalLinePoint c y-z))
    Integrable (fun y => G y*cap y) ∧
      ‖∫ y,G y*cap y‖ ≤
        (Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re)/|U-c| *h)*∫ y,‖G y‖ := by
  intro F cap
  let C := Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re)/|U-c| *h
  have hAway (i : Fin n) : U ≠ x i := by
    intro he
    rw [he] at hFar
    have hSqrt := Real.sqrt_nonneg ((n:ℝ)*t)
    linarith only [hFar,hSource i,hSqrt]
  have hCapCont : Continuous cap :=
    continuous_dyson_native_vertical_cap_external_vertical_pole x t E U h c hAway hSeparate
  have hPoint (y : ℝ) : ‖G y*cap y‖ ≤ ‖G y‖*C := by
    have hSep : U ≠ (verticalLinePoint c y).re := by
      simpa only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
        Complex.ofReal_im,neg_zero,add_zero] using hSeparate
    have hCap := norm_dyson_native_vertical_cap_le x ht E U A hSource hFar hh
      (verticalLinePoint c y) hSep
    simp only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero] at hCap
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hCap (norm_nonneg _)
  have hInt := (hG.norm.mul_const C).mono'
    (hG.aestronglyMeasurable.mul hCapCont.aestronglyMeasurable) (ae_of_all _ hPoint)
  refine ⟨hInt,?_⟩
  have hBound := norm_integral_le_of_norm_le (hG.norm.mul_const C) (ae_of_all _ hPoint)
  rw [integral_mul_const] at hBound
  simpa only [C,mul_comm] using hBound

theorem tendsto_integrated_dyson_native_vertical_ascent_cap_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E A c : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ))
    {G : ℝ → ℂ} (hG : Integrable G) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Tendsto (fun q => ∫ y,G y*((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
      (fun z => (F z)⁻¹/(verticalLinePoint c y-z))) atTop (𝓝 0) := by
  intro F
  have hReal := tendsto_abs_re_shifted_ascent_atTop x ht E offset Z hUpper hPhase
  have hImagPhase : ∀ᶠ q in atTop,(finiteDysonPhase t E x (Z q)).im=offset.im :=
    Eventually.of_forall fun q => by rw [hPhase q];simp only [Complex.add_im,Complex.ofReal_im,add_zero]
  have hHeight : Tendsto (fun q => (Z q).im) atTop (𝓝 0) := by
    rcases tendsto_re_shifted_ascent_atTop_or_atBot x ht E offset Z hUpper hPhase with hRight|hLeft
    · exact tendsto_im_zero_of_phase_im_fixed_and_re_atTop x ht E offset.im Z
        (Eventually.of_forall fun q => (hUpper q).le) hImagPhase hRight
    · exact tendsto_im_zero_of_phase_im_fixed_and_re_atBot x ht E offset.im Z
        (Eventually.of_forall fun q => (hUpper q).le) hImagPhase hLeft
  have hQ : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  let B := ∫ y,‖G y‖
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  have hLimit : Tendsto (fun q => (Z q).im*B) atTop (𝓝 0) := by
    simpa only [zero_mul] using hHeight.mul_const B
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
  filter_upwards [hReal.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1),
    hReal.eventually_ge_atTop (|c|+1),hQ.eventually_ge_atTop (-offset.re)] with q hFar hSep hLarge
  have hTri : |(Z q).re| ≤ |(Z q).re-c|+|c| := by
    simpa only [sub_add_cancel] using abs_add_le ((Z q).re-c) c
  have hDen : 1 ≤ |(Z q).re-c| := by linarith only [hTri,hSep]
  have hDenPos : 0 < |(Z q).re-c| := by linarith only [hDen]
  have hSeparate : (Z q).re ≠ c := sub_ne_zero.mp (abs_pos.mp hDenPos)
  have hCap := (integrable_and_norm_integral_dyson_vertical_cap_outer_le x ht E (Z q).re A c
    hSource hFar (hUpper q) hSeparate hG).2
  have hEnd : verticalLinePoint (Z q).re (Z q).im=Z q := Complex.re_add_im (Z q)
  rw [hEnd,hPhase q] at hCap
  simp only [Complex.add_re,Complex.ofReal_re] at hCap
  have hExp : Real.exp (-(offset.re+q.val)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hLarge])
  have hRatio : Real.exp (-(offset.re+q.val))/|(Z q).re-c| ≤ 1 :=
    (div_le_one hDenPos).mpr (hExp.trans hDen)
  have hSmall := mul_le_mul_of_nonneg_right hRatio (hUpper q).le
  have hProduct := mul_le_mul_of_nonneg_right hSmall hB
  simp only [one_mul] at hProduct
  exact hCap.trans hProduct

theorem tendsto_integrated_dyson_native_vertical_ascent_count_cap_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E A c : ℝ)
    (hSource : ∀ i,|x i| ≤ A) (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Tendsto (fun q => ∫ y,I*((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
      (fun z => (F z)⁻¹*deriv F (verticalLinePoint c y)/(verticalLinePoint c y-z)))
      atTop (𝓝 0) := by
  intro F
  have hG : Integrable (fun y : ℝ => I*deriv F (verticalLinePoint c y)) :=
    (integrable_deriv_gaussianInverseHeat_vertical (dysonStartingPolynomial x) ht E c).const_mul I
  have hLimit := tendsto_integrated_dyson_native_vertical_ascent_cap_zero x ht E A c
    hSource offset Z hUpper hPhase hG
  have hEq (q : Ioi (0:ℝ)) (y : ℝ) :
      I*((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
        (fun z => (F z)⁻¹*deriv F (verticalLinePoint c y)/(verticalLinePoint c y-z))=
      (I*deriv F (verticalLinePoint c y))*
        ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
          (fun z => (F z)⁻¹/(verticalLinePoint c y-z)) := by
    have h : ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
        (fun z => (F z)⁻¹*deriv F (verticalLinePoint c y)/(verticalLinePoint c y-z))=
      deriv F (verticalLinePoint c y)*
        ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
          (fun z => (F z)⁻¹/(verticalLinePoint c y-z)) :=
      dyson_native_vertical_cap_integral_mul_const x t E (Z q).re (Z q).im
        (verticalLinePoint c y) (deriv F (verticalLinePoint c y))
    rw [h]
    ring
  simp_rw [hEq]
  exact hLimit

end

end AggarwalHuang
