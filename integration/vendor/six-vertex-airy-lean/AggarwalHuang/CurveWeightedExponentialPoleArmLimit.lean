import AggarwalHuang.CurveExponentialDoublePole
import AggarwalHuang.ExponentialDoublePoleFirstPrimitiveBounds
import AggarwalHuang.DysonGlobalRadialAscent

/-! # Signed one-arm exponential double-pole limits with actual complex weights -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem DysonContourArc.exponential_right_doublePole_integral_eq_deriv_endpoints
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b)
    {δ : ℝ} (hδ : 0 < δ) (w : ℂ)
    (hSlit : ∀ r ∈ Icc a b,γ.path r-w ∈ Complex.slitPlane) :
    γ.integral (fun z => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2)=
      scaledExponentialDoublePolePrimitiveDeriv δ (γ.path b-w)-
        scaledExponentialDoublePolePrimitiveDeriv δ (γ.path a-w) := by
  apply γ.integral_eq_sub_of_primitive hab (F:=fun z => scaledExponentialDoublePolePrimitiveDeriv δ (z-w))
  · rintro z ⟨r,hr,rfl⟩
    have h := (hasDerivAt_scaledExponentialDoublePolePrimitiveDeriv hδ (hSlit r hr)).comp
      (γ.path r) ((hasDerivAt_id (γ.path r)).sub_const w)
    simpa only [Function.comp_def,id_eq,mul_one] using h
  · apply (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).div
        ((continuousOn_id.sub continuousOn_const).pow 2)
    rintro _ ⟨r,hr,rfl⟩
    exact pow_ne_zero _ (Complex.slitPlane_ne_zero (hSlit r hr))

theorem tendsto_re_scaledFirstPrimitive_weighted_reflection_of_right_infinity
    {α : Type*} {F : Filter α} (Z : α → ℂ) {δ : ℝ} (hδ : 0 < δ) (w c : ℂ)
    (hRe : Tendsto (fun q => (Z q).re) F atTop)
    (hHeight : Tendsto (fun q => (Z q).im) F (𝓝 0)) :
    Tendsto (fun q =>
      (c*scaledExponentialDoublePolePrimitiveDeriv δ (Z q-w)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (Z q-conj w)).re) F (𝓝 0) := by
  have hAbs : Tendsto (fun q => |(Z q).im|) F (𝓝 (0:ℝ)) := by simpa only [abs_zero] using hHeight.abs
  apply tendsto_re_scaledExponentialFirstPrimitive_weighted_reflection_zero Z (fun _ => w) hδ c hHeight
  · filter_upwards [hAbs.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with q hq
    change |(Z q).im|+|w.im| ≤ 1+|w.im|
    linarith only [hq]
  · filter_upwards [hRe.eventually_ge_atTop (w.re+1)] with q hq
    linarith only [hq]

theorem tendsto_right_arm_weighted_reflected_exponential_doublePole_integral
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun r => (Z r).re) atTop atTop)
    (hHeight : Tendsto (fun r => (Z r).im) atTop (𝓝 0))
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (w c : ℂ) (hw : 0 < w.im)
    (hUpper : ∀ r,0 < (Z r).im)
    (hSlit : ∀ r,a ≤ r → Z r-w ∈ Complex.slitPlane) :
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc Z hDiff hVel a R
      (c*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2)-
        conj c*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(z-conj w))/(z-conj w)^2)).re) atTop
      (𝓝 (-(c*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-w)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-conj w)).re)) := by
  have hRemote := tendsto_re_scaledFirstPrimitive_weighted_reflection_of_right_infinity Z hδ w c hRe hHeight
  have hLimit : Tendsto (fun R : ℝ =>
      ((c*scaledExponentialDoublePolePrimitiveDeriv δ (Z R-w)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (Z R-conj w))-
       (c*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-w)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-conj w))).re) atTop
      (𝓝 (-(c*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-w)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-conj w)).re)) := by
    simpa only [Complex.sub_re,zero_sub] using hRemote.sub (tendsto_const_nhds (x:=
      (c*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-w)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (Z a-conj w)).re))
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop a] with R hR
  let γ := c1DysonContourArc Z hDiff hVel a R
  have hFirst := γ.exponential_right_doublePole_integral_eq_deriv_endpoints hR hδ w (fun r hr => hSlit r hr.1)
  have hSecond := γ.exponential_right_doublePole_integral_eq_deriv_endpoints hR hδ (conj w) (by
    intro r hr
    apply Complex.mem_slitPlane_iff.mpr
    right
    have h : 0 < (Z r-conj w).im := by
      simp only [Complex.sub_im,Complex.conj_im]
      linarith only [hUpper r,hw]
    exact h.ne')
  change _=(c*γ.integral _-conj c*γ.integral _).re
  rw [hFirst,hSecond]
  congr 1
  change _=c*(scaledExponentialDoublePolePrimitiveDeriv δ (Z R-w)-
    scaledExponentialDoublePolePrimitiveDeriv δ (Z a-w))-
    conj c*(scaledExponentialDoublePolePrimitiveDeriv δ (Z R-conj w)-
      scaledExponentialDoublePolePrimitiveDeriv δ (Z a-conj w))
  ring


theorem tendsto_left_arm_weighted_reflected_exponential_doublePole_integral
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun r => (Z r).re) atBot atBot)
    (hHeight : Tendsto (fun r => (Z r).im) atBot (𝓝 0))
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (w c : ℂ) (hw : 0 < w.im)
    (hUpper : ∀ r,0 < (Z r).im)
    (hSlit : ∀ r,r ≤ a → w-Z r ∈ Complex.slitPlane) :
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc Z hDiff hVel (-R) a
      (c*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2)-
        conj c*γ.integral (fun z => Complex.exp (-(δ:ℂ)*(conj w-z))/(conj w-z)^2)).re) atTop
      (𝓝 (-(c*scaledExponentialDoublePolePrimitiveDeriv δ (w-Z a)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (conj w-Z a)).re)) := by
  have hReNeg : Tendsto (fun R : ℝ => (-Z (-R)).re) atTop atTop := by
    simpa only [Function.comp_def,Complex.neg_re] using
      tendsto_neg_atBot_atTop.comp (hRe.comp tendsto_neg_atTop_atBot)
  have hHeightNeg : Tendsto (fun R : ℝ => (-Z (-R)).im) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.neg_im,neg_zero] using (hHeight.comp tendsto_neg_atTop_atBot).neg
  have hRemoteRaw := tendsto_re_scaledFirstPrimitive_weighted_reflection_of_right_infinity
    (fun R : ℝ => -Z (-R)) hδ (-w) c hReNeg hHeightNeg
  have hRemote : Tendsto (fun R : ℝ =>
      (c*scaledExponentialDoublePolePrimitiveDeriv δ (w-Z (-R))-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (conj w-Z (-R))).re) atTop (𝓝 0) := by
    have hA (R : ℝ) : -Z (-R)-(-w)=w-Z (-R) := by ring
    have hB (R : ℝ) : -Z (-R)-conj (-w)=conj w-Z (-R) := by rw [map_neg];ring
    simpa only [hA,hB] using hRemoteRaw
  have hLimit : Tendsto (fun R : ℝ =>
      ((c*scaledExponentialDoublePolePrimitiveDeriv δ (w-Z (-R))-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (conj w-Z (-R)))-
       (c*scaledExponentialDoublePolePrimitiveDeriv δ (w-Z a)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (conj w-Z a))).re) atTop
      (𝓝 (-(c*scaledExponentialDoublePolePrimitiveDeriv δ (w-Z a)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (conj w-Z a)).re)) := by
    simpa only [Complex.sub_re,zero_sub] using hRemote.sub (tendsto_const_nhds (x:=
      (c*scaledExponentialDoublePolePrimitiveDeriv δ (w-Z a)-
        conj c*scaledExponentialDoublePolePrimitiveDeriv δ (conj w-Z a)).re))
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (-a)] with R hR
  have hOrder : -R ≤ a := by linarith only [hR]
  let γ := c1DysonContourArc Z hDiff hVel (-R) a
  have hFirst := γ.exponential_doublePole_integral_eq_deriv_endpoints hOrder hδ w (fun r hr => hSlit r hr.2)
  have hSecond := γ.exponential_doublePole_integral_eq_deriv_endpoints hOrder hδ (conj w) (by
    intro r hr
    apply Complex.mem_slitPlane_iff.mpr
    right
    have h : (conj w-Z r).im < 0 := by
      simp only [Complex.sub_im,Complex.conj_im]
      linarith only [hUpper r,hw]
    exact h.ne)
  change _=(c*γ.integral _-conj c*γ.integral _).re
  rw [hFirst,hSecond]
  congr 1
  change _=c*(scaledExponentialDoublePolePrimitiveDeriv δ (w-Z (-R))-
    scaledExponentialDoublePolePrimitiveDeriv δ (w-Z a))-
    conj c*(scaledExponentialDoublePolePrimitiveDeriv δ (conj w-Z (-R))-
      scaledExponentialDoublePolePrimitiveDeriv δ (conj w-Z a))
  ring

end
end AggarwalHuang
