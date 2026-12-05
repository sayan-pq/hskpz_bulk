module

public import HalfSpaceKPZ.Polymer.LocalLaplaceUniqueness
public import HalfSpaceKPZ.Polymer.LaplaceLawUniqueness

/-! # Laplace uniqueness for the restrictions of an integrable density -/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem ofReal_toReal_sub_neg (x : ℝ) :
    (ENNReal.ofReal x).toReal-(ENNReal.ofReal (-x)).toReal = x := by
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.toReal_ofReal hx,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx),ENNReal.toReal_zero,sub_zero]
  · rw [ENNReal.ofReal_of_nonpos hx,ENNReal.toReal_zero,ENNReal.toReal_ofReal (neg_nonneg.mpr hx),zero_sub,neg_neg]

private theorem toReal_ofReal_le_abs (x : ℝ) : (ENNReal.ofReal x).toReal ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [ENNReal.toReal_ofReal hx,abs_of_nonneg hx]
  · rw [ENNReal.ofReal_of_nonpos hx,ENNReal.toReal_zero]
    exact abs_nonneg _

private theorem integrable_positivePart_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hI : Integrable (fun x ↦ f x*g x) μ) :
    Integrable (fun x ↦ (ENNReal.ofReal (f x)).toReal*g x) μ := by
  refine hI.norm.mono' (((ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp mf)).mul mg).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg,Real.norm_eq_abs (f x)]
  exact mul_le_mul_of_nonneg_right (toReal_ofReal_le_abs (f x)) (norm_nonneg _)

private theorem signed_integral_eq_positivePart_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hI : Integrable (fun x ↦ f x*g x) μ) :
    (∫ x, f x*g x ∂μ) =
      (∫ x, g x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) -
      ∫ x, g x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (-f x)) := by
  have hN : Integrable (fun x ↦ (-f x)*g x) μ :=
    hI.neg.congr (ae_of_all _ fun x ↦ (neg_mul (f x) (g x)).symm)
  have mNeg : Measurable (fun x ↦ -f x) := mf.neg
  have mP : Measurable (fun x ↦ ENNReal.ofReal (f x)) := ENNReal.measurable_ofReal.comp mf
  have mM : Measurable (fun x ↦ ENNReal.ofReal (-f x)) := ENNReal.measurable_ofReal.comp mf.neg
  rw [integral_withDensity_eq_integral_toReal_smul mP
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul mM
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  rw [← integral_sub (integrable_positivePart_mul mf mg hI) (integrable_positivePart_mul mNeg mg hN)]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by dsimp only; rw [← sub_mul,ofReal_toReal_sub_neg]

private theorem setIntegral_eq_zero_of_eq_map_positiveParts {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f X : Ω → ℝ} (mf : Measurable f) (mX : Measurable X) (hf : Integrable f μ)
    (hMap : (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).map X =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (-f x))).map X) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in X ⁻¹' s, f x ∂μ) = 0 := by
  let P := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let M := μ.withDensity (fun x ↦ ENNReal.ofReal (-f x))
  have hR := congrArg (fun ρ : Measure ℝ ↦ ρ s) hMap
  rw [Measure.map_apply mX hs,Measure.map_apply mX hs] at hR
  have hI : Integrable (fun x ↦ f x*(1:ℝ)) (μ.restrict (X ⁻¹' s)) := by
    simpa only [IntegrableOn,mul_one] using hf.integrableOn (s := X ⁻¹' s)
  have h := signed_integral_eq_positivePart_sub mf (measurable_const (a := (1:ℝ))) hI
  simp only [mul_one,← restrict_withDensity (mX hs),setIntegral_const,smul_eq_mul] at h
  change (∫ x in X ⁻¹' s, f x ∂μ) = P.real (X ⁻¹' s)-M.real (X ⁻¹' s) at h
  change P (X ⁻¹' s) = M (X ⁻¹' s) at hR
  exact h.trans (sub_eq_zero.mpr (congrArg ENNReal.toReal hR))

/-- A signed density whose bilateral Laplace integrals vanish in a
neighborhood of zero has zero integral on each level-set preimage. -/
theorem setIntegral_eq_zero_of_local_bilateralLaplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f X : Ω → ℝ} (mf : Measurable f) (mX : Measurable X) (hf : Integrable f μ)
    {δ : ℝ} (hδ : 0 < δ) (hI : ∀ t ∈ Ioo (-δ) δ, Integrable (fun x ↦ f x*exp (t*X x)) μ)
    (hZero : ∀ t ∈ Ioo (-δ) δ, (∫ x, f x*exp (t*X x) ∂μ) = 0) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in X ⁻¹' s, f x ∂μ) = 0 := by
  let P := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let M := μ.withDensity (fun x ↦ ENNReal.ofReal (-f x))
  let _ : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hf.2
  let _ : IsFiniteMeasure M := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have mE (t : ℝ) : Measurable (fun x ↦ exp (t*X x)) := (mX.const_mul t).exp
  have hIP (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : Integrable (fun x ↦ exp (t*X x)) P := by
    apply (integrable_withDensity_iff (ENNReal.measurable_ofReal.comp mf)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr
    simpa only [smul_eq_mul,Function.comp_apply,mul_comm] using
      integrable_positivePart_mul mf (mE t) (hI t ht)
  have hIM (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : Integrable (fun x ↦ exp (t*X x)) M := by
    apply (integrable_withDensity_iff (ENNReal.measurable_ofReal.comp mf.neg)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr
    have hi : Integrable (fun x ↦ (-f x)*exp (t*X x)) μ :=
      (hI t ht).neg.congr (ae_of_all _ fun x ↦ (neg_mul (f x) (exp (t*X x))).symm)
    simpa only [smul_eq_mul,Function.comp_apply,Pi.neg_apply,mul_comm] using
      integrable_positivePart_mul mf.neg (mE t) hi
  have hEq (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      (∫ x, exp (t*X x) ∂P) = ∫ x, exp (t*X x) ∂M := by
    exact sub_eq_zero.mp ((signed_integral_eq_positivePart_sub mf (mE t) (hI t ht)).symm.trans (hZero t ht))
  have hMap := map_eq_of_integral_exp_mul_eq_near_zero mX.aemeasurable mX.aemeasurable hδ hIP hIM hEq
  exact setIntegral_eq_zero_of_eq_map_positiveParts mf mX hf hMap hs

private theorem ofReal_weight_re_im_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} {g : Ω → ℝ} (h : Integrable (fun x ↦ f x*(g x:ℂ)) μ) :
    Integrable (fun x ↦ (f x).re*g x) μ ∧ Integrable (fun x ↦ (f x).im*g x) μ := by
  exact ⟨h.re.congr (ae_of_all _ fun x ↦ by simp),
    h.im.congr (ae_of_all _ fun x ↦ by simp)⟩

private theorem ofReal_weight_re_im_integral_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} {g : Ω → ℝ} (h : Integrable (fun x ↦ f x*(g x:ℂ)) μ)
    (hZ : (∫ x, f x*(g x:ℂ) ∂μ) = 0) :
    (∫ x, (f x).re*g x ∂μ) = 0 ∧ (∫ x, (f x).im*g x ∂μ) = 0 := by
  have hR := integral_re h
  have hM := integral_im h
  rw [hZ] at hR hM
  exact ⟨by simpa [RCLike.re_eq_complex_re,Complex.mul_re] using hR,
    by simpa [RCLike.im_eq_complex_im,Complex.mul_im,mul_comm] using hM⟩

/-- The local bilateral Laplace selection rule also holds for complex
integrable densities. -/
theorem setIntegral_complex_eq_zero_of_local_bilateralLaplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {X : Ω → ℝ} (mf : Measurable f) (mX : Measurable X) (hf : Integrable f μ)
    {δ : ℝ} (hδ : 0 < δ) (hI : ∀ t ∈ Ioo (-δ) δ, Integrable (fun x ↦ f x*(exp (t*X x):ℂ)) μ)
    (hZero : ∀ t ∈ Ioo (-δ) δ, (∫ x, f x*(exp (t*X x):ℂ) ∂μ) = 0) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in X ⁻¹' s, f x ∂μ) = 0 := by
  have hR := setIntegral_eq_zero_of_local_bilateralLaplace (Complex.continuous_re.measurable.comp mf) mX hf.re
    hδ (fun t ht ↦ (ofReal_weight_re_im_integrable (hI t ht)).1)
    (fun t ht ↦ (ofReal_weight_re_im_integral_zero (hI t ht) (hZero t ht)).1) hs
  have hM := setIntegral_eq_zero_of_local_bilateralLaplace (Complex.continuous_im.measurable.comp mf) mX hf.im
    hδ (fun t ht ↦ (ofReal_weight_re_im_integrable (hI t ht)).2)
    (fun t ht ↦ (ofReal_weight_re_im_integral_zero (hI t ht) (hZero t ht)).2) hs
  have hOn : Integrable f (μ.restrict (X ⁻¹' s)) := hf.integrableOn
  apply Complex.ext
  · rw [Complex.zero_re,← RCLike.re_eq_complex_re,← integral_re hOn]
    exact hR
  · rw [Complex.zero_im,← RCLike.im_eq_complex_im,← integral_im hOn]
    exact hM

/-- A signed density whose nonnegative integer Laplace integrals vanish
against a nonnegative statistic also vanishes on each level-set preimage. -/
theorem setIntegral_eq_zero_of_nonnegative_laplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f X : Ω → ℝ} (mf : Measurable f) (mX : Measurable X) (hf : Integrable f μ)
    (hX : ∀ x, 0 ≤ X x) (hZero : ∀ n : ℕ, (∫ x, f x*exp (-(n:ℝ)*X x) ∂μ) = 0)
    {s : Set ℝ} (hs : MeasurableSet s) : (∫ x in X ⁻¹' s, f x ∂μ) = 0 := by
  let P := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let M := μ.withDensity (fun x ↦ ENNReal.ofReal (-f x))
  let _ : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hf.2
  let _ : IsFiniteMeasure M := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hEq (n : ℕ) : (∫ x, exp (-(n:ℝ)*X x) ∂P) = ∫ x, exp (-(n:ℝ)*X x) ∂M := by
    have hI : Integrable (fun x ↦ f x*exp (-(n:ℝ)*X x)) μ := by
      refine hf.norm.mono' ((mf.mul ((mX.const_mul _).exp)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul,Real.norm_of_nonneg (exp_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (hX x)))
    exact sub_eq_zero.mp ((signed_integral_eq_positivePart_sub mf ((mX.const_mul _).exp)
      hI).symm.trans (hZero n))
  have hMap := map_eq_of_integral_exp_neg_natMul mX.aemeasurable mX.aemeasurable
    (ae_of_all _ hX) (ae_of_all _ hX) hEq
  exact setIntegral_eq_zero_of_eq_map_positiveParts mf mX hf hMap hs

/-- The nonnegative integer Laplace selection rule also holds for complex
integrable densities. -/
theorem setIntegral_complex_eq_zero_of_nonnegative_laplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {X : Ω → ℝ} (mf : Measurable f) (mX : Measurable X) (hf : Integrable f μ)
    (hX : ∀ x, 0 ≤ X x) (hZero : ∀ n : ℕ, (∫ x, f x*(exp (-(n:ℝ)*X x):ℂ) ∂μ) = 0)
    {s : Set ℝ} (hs : MeasurableSet s) : (∫ x in X ⁻¹' s, f x ∂μ) = 0 := by
  have hI (n : ℕ) : Integrable (fun x ↦ f x*(exp (-(n:ℝ)*X x):ℂ)) μ := by
    refine hf.norm.mono' ((mf.mul (Complex.continuous_ofReal.measurable.comp
      ((mX.const_mul _).exp))).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (hX x)))
  have hR := setIntegral_eq_zero_of_nonnegative_laplace (Complex.continuous_re.measurable.comp mf) mX hf.re
    hX (fun n ↦ (ofReal_weight_re_im_integral_zero (hI n) (hZero n)).1) hs
  have hM := setIntegral_eq_zero_of_nonnegative_laplace (Complex.continuous_im.measurable.comp mf) mX hf.im
    hX (fun n ↦ (ofReal_weight_re_im_integral_zero (hI n) (hZero n)).2) hs
  have hOn : Integrable f (μ.restrict (X ⁻¹' s)) := hf.integrableOn
  apply Complex.ext
  · rw [Complex.zero_re,← RCLike.re_eq_complex_re,← integral_re hOn]
    exact hR
  · rw [Complex.zero_im,← RCLike.im_eq_complex_im,← integral_im hOn]
    exact hM

private theorem integral_mul_comp_eq_zero_of_level_sets {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f X : Ω → ℝ} {g : ℝ → ℝ} (mf : Measurable f) (mX : Measurable X)
    (mg : Measurable g) (hf : Integrable f μ) (hI : Integrable (fun x ↦ f x*g (X x)) μ)
    (hZero : ∀ s : Set ℝ, MeasurableSet s → (∫ x in X ⁻¹' s, f x ∂μ) = 0) :
    (∫ x, f x*g (X x) ∂μ) = 0 := by
  let P := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let M := μ.withDensity (fun x ↦ ENNReal.ofReal (-f x))
  let _ : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hf.2
  let _ : IsFiniteMeasure M := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hMaps : P.map X = M.map X := by
    ext s hs
    rw [Measure.map_apply mX hs,Measure.map_apply mX hs]
    have hI₁ : Integrable (fun x ↦ f x*(1:ℝ)) (μ.restrict (X ⁻¹' s)) := by
      simpa only [IntegrableOn,mul_one] using hf.integrableOn (s := X ⁻¹' s)
    have h := signed_integral_eq_positivePart_sub mf (measurable_const (a := (1:ℝ))) hI₁
    simp only [mul_one,← restrict_withDensity (mX hs),setIntegral_const,smul_eq_mul] at h
    change (∫ x in X ⁻¹' s, f x ∂μ) = P.real (X ⁻¹' s)-M.real (X ⁻¹' s) at h
    rw [hZero s hs] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top M _)).mp (sub_eq_zero.mp h.symm)
  have mgX : Measurable (fun x ↦ g (X x)) := mg.comp mX
  rw [signed_integral_eq_positivePart_sub mf mgX hI]
  change (∫ x, g (X x) ∂P) - (∫ x, g (X x) ∂M) = 0
  rw [← integral_map mX.aemeasurable mg.aestronglyMeasurable,
    ← integral_map mX.aemeasurable mg.aestronglyMeasurable,hMaps,sub_self]

/-- Once the integrals of a complex density on all level-set preimages
vanish, its integral against every integrable real test of that statistic vanishes. -/
theorem integral_complex_mul_ofReal_comp_eq_zero_of_level_sets {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {g : ℝ → ℝ} {Y : Ω → ℝ} (mf : Measurable f)
    (mY : Measurable Y) (mg : Measurable g) (hf : Integrable f μ)
    (hI : Integrable (fun x ↦ f x*(g (Y x):ℂ)) μ)
    (hZero : ∀ s : Set ℝ, MeasurableSet s → (∫ x in Y ⁻¹' s, f x ∂μ) = 0) :
    (∫ x, f x*(g (Y x):ℂ) ∂μ) = 0 := by
  have hPart := ofReal_weight_re_im_integrable hI
  have hR := integral_re hI
  have hM := integral_im hI
  have mfR : Measurable (fun x ↦ (f x).re) := Complex.continuous_re.measurable.comp mf
  have mfM : Measurable (fun x ↦ (f x).im) := Complex.continuous_im.measurable.comp mf
  apply Complex.ext
  · rw [Complex.zero_re,← RCLike.re_eq_complex_re,← hR]
    simp only [RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply integral_mul_comp_eq_zero_of_level_sets mfR mY mg hf.re hPart.1
    intro s hs
    have h := integral_re (hf.integrableOn (s := Y ⁻¹' s))
    simpa only [RCLike.re_eq_complex_re,hZero s hs,Complex.zero_re] using h
  · rw [Complex.zero_im,← RCLike.im_eq_complex_im,← hM]
    simp only [RCLike.im_eq_complex_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    apply integral_mul_comp_eq_zero_of_level_sets mfM mY mg hf.im hPart.2
    intro s hs
    have h := integral_im (hf.integrableOn (s := Y ⁻¹' s))
    simpa only [RCLike.im_eq_complex_im,hZero s hs,Complex.zero_im] using h

/-- Once every level-set preimage of a statistic has zero integral, every
integrable complex test of the statistic has zero integral. -/
theorem integral_complex_mul_comp_eq_zero_of_level_sets {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {g : ℝ → ℂ} {Y : Ω → ℝ} (mf : Measurable f)
    (mY : Measurable Y) (mg : Measurable g) (hf : Integrable f μ)
    (hI : Integrable (fun x ↦ f x * g (Y x)) μ)
    (hZero : ∀ s : Set ℝ, MeasurableSet s → (∫ x in Y ⁻¹' s, f x ∂μ) = 0) :
    (∫ x, f x * g (Y x) ∂μ) = 0 := by
  let gR (z : ℝ) : ℝ := (g z).re
  let gI (z : ℝ) : ℝ := (g z).im
  have mR : Measurable gR := Complex.continuous_re.measurable.comp mg
  have mI : Measurable gI := Complex.continuous_im.measurable.comp mg
  have mRC : Measurable (fun x ↦ (gR (Y x) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (mR.comp mY)
  have mIC : Measurable (fun x ↦ (gI (Y x) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (mI.comp mY)
  have hR : Integrable (fun x ↦ f x * (gR (Y x) : ℂ)) μ := by
    refine hI.norm.mono' (mf.mul mRC).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)
  have hM : Integrable (fun x ↦ f x * (gI (Y x) : ℂ)) μ := by
    refine hI.norm.mono' (mf.mul mIC).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (norm_nonneg _)
  have he (x : Ω) :
      f x * g (Y x) = f x * (gR (Y x) : ℂ) + (f x * (gI (Y x) : ℂ)) * Complex.I := by
    rw [mul_assoc, ← mul_add]
    congr 1
    exact (Complex.re_add_im _).symm
  rw [integral_congr_ae (ae_of_all _ he), integral_add hR (hM.mul_const _),
    integral_mul_const, integral_complex_mul_ofReal_comp_eq_zero_of_level_sets mf mY mR hf hR hZero,
    integral_complex_mul_ofReal_comp_eq_zero_of_level_sets mf mY mI hf hM hZero, zero_mul, zero_add]

end HalfSpaceKPZ.Polymer
