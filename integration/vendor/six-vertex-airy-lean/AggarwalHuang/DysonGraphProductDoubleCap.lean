import AggarwalHuang.DysonGraphProductGlobalCapDomination

/-! # Both true graph-product ascent caps vanish together -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem norm_reflected_vertical_arc_integral_le (U h C : ℝ) (hh : 0 ≤ h)
    (e : Bool) (H : ℂ → ℂ)
    (hH : ∀ y ∈ Icc (0:ℝ) h,‖H (dysonConjugateIf e (verticalLinePoint U y))‖ ≤ C) :
    let γ := (VerticalGraph.vertical U).arc 0 h
    ‖(if e then γ.conjugate else γ).integral H‖ ≤ C*h := by
  intro γ
  have hPoint (y : ℝ) (hy : y ∈ uIoc (0:ℝ) h) :
      ‖dysonConjugateIf e I*H (dysonConjugateIf e (verticalLinePoint U y))‖ ≤ C := by
    rw [uIoc_of_le hh] at hy
    simpa only [norm_mul,norm_dysonConjugateIf,norm_I,one_mul] using hH y ⟨hy.1.le,hy.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
  cases e <;> simpa only [γ,DysonContourArc.integral,DysonContourArc.conjugate,VerticalGraph.arc,
    VerticalGraph.vertical,dysonConjugateIf,Bool.false_eq_true,↓reduceIte,sub_zero,abs_of_nonneg hh] using h

theorem norm_inverseGaussian_dyson_reflected_cap_le_one {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E U A h : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|) (hh : 0 < h)
    (hPhase : 0 ≤ (finiteDysonPhase t E x (verticalLinePoint U h)).re)
    (e : Bool) {y : ℝ} (hy : y ∈ Icc (0:ℝ) h) :
    ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
      (dysonConjugateIf e (verticalLinePoint U y)))⁻¹‖ ≤ 1 := by
  have h := (norm_inv_gaussian_dyson_vertical_cap_far_le x ht E U A hSource hFar hy.1 hy.2 hh).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hPhase))
  cases e <;> simpa only [dysonConjugateIf,Bool.false_eq_true,↓reduceIte,norm_inv,
    gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj] using h

theorem norm_dysonGraphTwoPoleOuterKernel_twoExterior_le {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂) (z₁ z₂ : ℂ)
    (hExt₁ : max (B₁+1) (B₂+1) ≤ |z₁.re|) (hExt₂ : max (B₁+1) (B₂+1) ≤ |z₂.re|)
    (hInv₁ : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹‖ ≤ 1)
    (hInv₂ : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹‖ ≤ 1) :
    ‖dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂‖ ≤
      (∫ y,‖G₁.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G₁.path y)‖)*
      (∫ y,‖G₂.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (G₂.path y)‖) := by
  have h₁ := G₁.gaussian_twoPole_exterior_integrable_integral_norm_le hB₁ hVel₁ hM₁
    (dysonStartingPolynomial x) ht a z₁ z₂ ((le_max_left _ _).trans hExt₁) ((le_max_left _ _).trans hExt₂)
  have h₂ := G₂.gaussian_twoPole_exterior_integrable_integral_norm_le hB₂ hVel₂ hM₂
    (dysonStartingPolynomial x) ht b z₁ z₂ ((le_max_right _ _).trans hExt₁) ((le_max_right _ _).trans hExt₂)
  have hJ₁ := (norm_integral_le_integral_norm (f := _)).trans h₁.2
  have hJ₂ := (norm_integral_le_integral_norm (f := _)).trans h₂.2
  have hN₁ : 0 ≤ ∫ y,‖G₁.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G₁.path y)‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hN₂ : 0 ≤ ∫ y,‖G₂.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (G₂.path y)‖ := integral_nonneg (fun _ => norm_nonneg _)
  unfold dysonGraphTwoPoleOuterKernel
  rw [div_eq_mul_inv,mul_inv_rev,norm_mul,norm_mul,norm_mul]
  have hInv : ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹‖*
      ‖(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁)⁻¹‖ ≤ 1 := by
    simpa only [mul_one] using mul_le_mul hInv₂ hInv₁ (norm_nonneg _) zero_le_one
  simpa only [mul_one] using mul_le_mul (mul_le_mul hJ₁ hJ₂ (norm_nonneg _) hN₁)
    hInv (by positivity) (mul_nonneg hN₁ hN₂)

theorem tendsto_dysonGraphProduct_double_vertical_ascent_caps_zero {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G₁ G₂ : VerticalGraph) {B₁ M₁ B₂ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hVel₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁)
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hVel₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂)
    (offset₁ offset₂ : ℂ) (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hUpper₁ : ∀ q,0 < (Z₁ q).im) (hUpper₂ : ∀ q,0 < (Z₂ q).im)
    (hPhase₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=offset₁+(q.val:ℂ))
    (hPhase₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=offset₂+(q.val:ℂ)) (e f : Bool) :
    Tendsto (fun q : Ioi (0:ℝ)×Ioi (0:ℝ) =>
      let γ₁ := (VerticalGraph.vertical (Z₁ q.1).re).arc 0 (Z₁ q.1).im
      let γ₂ := (VerticalGraph.vertical (Z₂ q.2).re).arc 0 (Z₂ q.2).im
      (if e then γ₁.conjugate else γ₁).integral (fun z₁ =>
        (if f then γ₂.conjugate else γ₂).integral (fun z₂ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂)))
      (atTop ×ˢ atTop) (𝓝 0) := by
  let N := (∫ y,‖G₁.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G₁.path y)‖)*
    (∫ y,‖G₂.velocity y*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (G₂.path y)‖)
  have hReal₁ := tendsto_abs_re_shifted_ascent_atTop x ht b offset₁ Z₁ hUpper₁ hPhase₁
  have hReal₂ := tendsto_abs_re_shifted_ascent_atTop x ht a offset₂ Z₂ hUpper₂ hPhase₂
  have hQ : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ) atTop atTop := tendsto_comp_val_Ioi_atTop.mpr tendsto_id
  have hH₁ := tendsto_shifted_dyson_ascent_height_zero x ht b offset₁ Z₁ hUpper₁ hPhase₁
  have hH₂ := tendsto_shifted_dyson_ascent_height_zero x ht a offset₂ Z₂ hUpper₂ hPhase₂
  have hLimit : Tendsto (fun q : Ioi (0:ℝ)×Ioi (0:ℝ) => N*(Z₁ q.1).im*(Z₂ q.2).im)
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using ((hH₁.comp tendsto_fst).const_mul N).mul (hH₂.comp tendsto_snd)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLimit
  have hData₁ := (hReal₁.eventually_ge_atTop (max (B₁+1) (B₂+1))).and
    ((hReal₁.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1)).and (hQ.eventually_ge_atTop (-offset₁.re)))
  have hData₂ := (hReal₂.eventually_ge_atTop (max (B₁+1) (B₂+1))).and
    ((hReal₂.eventually_ge_atTop (A+Real.sqrt ((n:ℝ)*t)+1)).and (hQ.eventually_ge_atTop (-offset₂.re)))
  filter_upwards [hData₁.prod_mk hData₂] with q hq
  have hP₁ : 0 ≤ (finiteDysonPhase t b x (verticalLinePoint (Z₁ q.1).re (Z₁ q.1).im)).re := by
    rw [show verticalLinePoint (Z₁ q.1).re (Z₁ q.1).im=Z₁ q.1 from Complex.re_add_im _,hPhase₁]
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith only [hq.1.2.2]
  have hP₂ : 0 ≤ (finiteDysonPhase t a x (verticalLinePoint (Z₂ q.2).re (Z₂ q.2).im)).re := by
    rw [show verticalLinePoint (Z₂ q.2).re (Z₂ q.2).im=Z₂ q.2 from Complex.re_add_im _,hPhase₂]
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith only [hq.2.2.2]
  let γ₂ := (VerticalGraph.vertical (Z₂ q.2).re).arc 0 (Z₂ q.2).im
  have hInner (y₁ : ℝ) (hy₁ : y₁ ∈ Icc (0:ℝ) (Z₁ q.1).im) :
      ‖(if f then γ₂.conjugate else γ₂).integral (fun z₂ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂
        (dysonConjugateIf e (verticalLinePoint (Z₁ q.1).re y₁)) z₂)‖ ≤ N*(Z₂ q.2).im := by
    apply norm_reflected_vertical_arc_integral_le _ _ N (hUpper₂ q.2).le f
    intro y₂ hy₂
    apply norm_dysonGraphTwoPoleOuterKernel_twoExterior_le x ht a b G₁ G₂ hB₁ hVel₁ hM₁ hB₂ hVel₂ hM₂
    · simpa only [re_dysonConjugateIf,verticalLinePoint_re] using hq.1.1
    · simpa only [re_dysonConjugateIf,verticalLinePoint_re] using hq.2.1
    · exact norm_inverseGaussian_dyson_reflected_cap_le_one x ht b _ A _ hSource hq.1.2.1 (hUpper₁ q.1) hP₁ e hy₁
    · exact norm_inverseGaussian_dyson_reflected_cap_le_one x ht a _ A _ hSource hq.2.2.1 (hUpper₂ q.2) hP₂ f hy₂
  have hOuter := norm_reflected_vertical_arc_integral_le (Z₁ q.1).re (Z₁ q.1).im
    (N*(Z₂ q.2).im) (hUpper₁ q.1).le e
    (fun z₁ => (if f then γ₂.conjugate else γ₂).integral
      (fun z₂ => dysonGraphTwoPoleOuterKernel x t a b G₁ G₂ z₁ z₂)) hInner
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hOuter

end
end AggarwalHuang
