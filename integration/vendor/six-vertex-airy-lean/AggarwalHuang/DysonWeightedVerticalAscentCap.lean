import AggarwalHuang.DysonVerticalAscentCap

/-! # Actual ascent caps vanish for every eventually uniformly bounded contour weight -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem norm_dyson_native_vertical_weighted_cap_le {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|)
    {h C : ℝ} (hh : 0 < h) (H : ℂ → ℂ)
    (hWeight : ∀ y ∈ Icc (0:ℝ) h,‖H (verticalLinePoint U y)‖ ≤ C) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    ‖((VerticalGraph.vertical U).arc 0 h).integral (fun z => (F z)⁻¹*H z)‖ ≤
      Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re)*C*h := by
  intro F
  have hPoint (y : ℝ) (hy : y ∈ uIoc (0:ℝ) h) :
      ‖I*((F (verticalLinePoint U y))⁻¹*H (verticalLinePoint U y))‖ ≤
        Real.exp (-(finiteDysonPhase t E x (verticalLinePoint U h)).re)*C := by
    rw [uIoc_of_le hh.le] at hy
    have hInv := norm_inv_gaussian_dyson_vertical_cap_far_le x ht E U A hSource hFar hy.1.le hy.2 hh
    rw [norm_mul,norm_I,one_mul,norm_mul]
    exact mul_le_mul hInv (hWeight y ⟨hy.1.le,hy.2⟩) (norm_nonneg _) (Real.exp_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
  simpa only [DysonContourArc.integral,VerticalGraph.arc,VerticalGraph.vertical,
    sub_zero,abs_of_pos hh] using h

theorem tendsto_shifted_dyson_ascent_height_zero {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ))
    (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ)) :
    Tendsto (fun q => (Z q).im) atTop (𝓝 0) := by
  have hImag : ∀ᶠ q in atTop,(finiteDysonPhase t E x (Z q)).im=offset.im :=
    Eventually.of_forall fun q => by rw [hPhase q];simp only [Complex.add_im,Complex.ofReal_im,add_zero]
  rcases tendsto_re_shifted_ascent_atTop_or_atBot x ht E offset Z hUpper hPhase with hRight|hLeft
  · exact tendsto_im_zero_of_phase_im_fixed_and_re_atTop x ht E offset.im Z
      (Eventually.of_forall fun q => (hUpper q).le) hImag hRight
  · exact tendsto_im_zero_of_phase_im_fixed_and_re_atBot x ht E offset.im Z
      (Eventually.of_forall fun q => (hUpper q).le) hImag hLeft

theorem tendsto_dyson_native_vertical_weighted_ascent_cap_zero {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t E x (Z q)=offset+(q.val:ℂ))
    (H : Ioi (0:ℝ) → ℂ → ℂ)
    (hBound : ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ q in atTop,
      ∀ y ∈ Icc (0:ℝ) (Z q).im,‖H q (verticalLinePoint (Z q).re y)‖ ≤ C) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Tendsto (fun q => ((VerticalGraph.vertical (Z q).re).arc 0 (Z q).im).integral
      (fun z => (F z)⁻¹*H q z)) atTop (𝓝 0) := by
  intro F
  obtain ⟨C,hC,hBound⟩ := hBound
  have hReal := tendsto_abs_re_shifted_ascent_atTop x ht E offset Z hUpper hPhase
  have hHeight := tendsto_shifted_dyson_ascent_height_zero x ht E offset Z hUpper hPhase
  have hQ : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  have hLimit : Tendsto (fun q => C*(Z q).im) atTop (𝓝 0) := by
    simpa only [mul_zero] using hHeight.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
  filter_upwards [hBound,hReal.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1),
    hQ.eventually_ge_atTop (-offset.re)] with q hB hFar hLarge
  have hCap := norm_dyson_native_vertical_weighted_cap_le x ht E (Z q).re A hSource hFar (hUpper q) (H q) hB
  have hEnd : verticalLinePoint (Z q).re (Z q).im=Z q := Complex.re_add_im (Z q)
  rw [hEnd,hPhase q] at hCap
  simp only [Complex.add_re,Complex.ofReal_re] at hCap
  have hExp : Real.exp (-(offset.re+q.val)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hLarge])
  exact hCap.trans (by
    simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hExp (mul_nonneg hC (hUpper q).le))

end
end AggarwalHuang
