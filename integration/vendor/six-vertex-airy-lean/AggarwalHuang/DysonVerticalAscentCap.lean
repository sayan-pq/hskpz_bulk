import AggarwalHuang.DysonVerticalCapLogNorm
import AggarwalHuang.VerticalGraphDoublePole
import AggarwalHuang.DysonPhaseAscentHeight

/-!
# The native vertical ascent cap has a vanishing quantitative bound
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 600000

theorem norm_dyson_native_vertical_cap_le {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|)
    {h : ℝ} (hh : 0 < h) (w : ℂ) (hSeparate : U ≠ w.re) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖((VerticalGraph.vertical U).arc 0 h).integral (fun z => (F z)⁻¹/(w-z))‖ ≤
      Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re)/|U-w.re| *h := by
  intro F
  have hD : 0 < |U-w.re| := abs_pos.mpr (sub_ne_zero.mpr hSeparate)
  have hPoint (b : ℝ) (hb : b ∈ uIoc (0:ℝ) h) :
      ‖I*((F (verticalLinePoint U b))⁻¹/(w-verticalLinePoint U b))‖ ≤
        Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re)/|U-w.re| := by
    rw [uIoc_of_le hh.le] at hb
    have hInv := norm_inv_gaussian_dyson_vertical_cap_far_le x ht E U A hSource hFar
      hb.1.le hb.2 hh
    have hDen : |U-w.re| ≤ ‖w-verticalLinePoint U b‖ := by
      have hRe := Complex.abs_re_le_norm (w-verticalLinePoint U b)
      simpa only [verticalLinePoint,Complex.sub_re,Complex.add_re,Complex.ofReal_re,
        Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,abs_sub_comm] using hRe
    rw [norm_mul,Complex.norm_I,one_mul,norm_div]
    exact div_le_div₀ (Real.exp_nonneg _) hInv hD hDen
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
  simpa only [DysonContourArc.integral,VerticalGraph.arc,VerticalGraph.vertical,
    sub_zero,abs_of_pos hh] using h

theorem tendsto_dyson_native_vertical_ascent_cap_zero {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ)) (w : ℂ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Tendsto (fun q => ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
      (fun z => (F z)⁻¹/(w-z))) atTop (𝓝 0) := by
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
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hHeight
  filter_upwards [hReal.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1),
    hReal.eventually_ge_atTop (|w.re|+1),hQ.eventually_ge_atTop (-offset.re)] with q hFar hSep hLarge
  have hTri : |(Z q).re| ≤ |(Z q).re-w.re|+|w.re| := by
    simpa only [sub_add_cancel] using abs_add_le ((Z q).re-w.re) w.re
  have hDen : 1 ≤ |(Z q).re-w.re| := by linarith only [hTri,hSep]
  have hDenPos : 0 < |(Z q).re-w.re| := by linarith only [hDen]
  have hSeparate : (Z q).re ≠ w.re := sub_ne_zero.mp (abs_pos.mp hDenPos)
  have hCap := norm_dyson_native_vertical_cap_le x ht E (Z q).re A hSource hFar (hUpper q) w hSeparate
  have hEnd : verticalLinePoint (Z q).re (Z q).im=Z q := by
    exact Complex.re_add_im (Z q)
  rw [hEnd,hPhase q] at hCap
  simp only [Complex.add_re,Complex.ofReal_re] at hCap
  have hExp : Real.exp (-(offset.re+q.val)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hLarge])
  have hRatio : Real.exp (-(offset.re+q.val))/|(Z q).re-w.re| ≤ 1 :=
    (div_le_one hDenPos).mpr (hExp.trans hDen)
  exact hCap.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hRatio (hUpper q).le)

end

end AggarwalHuang
