import AggarwalHuang.CurveRationalTwoPoleArm
import AggarwalHuang.ExponentialDoublePolePrimitive

/-! # The damped two-pole primitive and its genuine signed left-arm limit -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000

def exponentialRationalTwoPolePrimitive (δ : ℝ) (w v z : ℂ) : ℂ :=
  (Complex.exp ((δ:ℂ)*w)*exponentialLogPrimitive ((δ:ℂ)*(w-z))-
    Complex.exp ((δ:ℂ)*v)*exponentialLogPrimitive ((δ:ℂ)*(v-z)))/(w-v)

def exponentialArmLogCut (δ : ℝ) (w v z : ℂ) : ℂ :=
  Complex.exp ((δ:ℂ)*w)*(exponentialLogPrimitive ((δ:ℂ)*(w-z))-
    exponentialLogPrimitive ((δ:ℂ)*(w-conj z)))-
  Complex.exp ((δ:ℂ)*v)*(exponentialLogPrimitive ((δ:ℂ)*(v-z))-
    exponentialLogPrimitive ((δ:ℂ)*(v-conj z)))

theorem hasDerivAt_exponentialRationalTwoPolePrimitive {δ : ℝ} (hδ : 0 < δ)
    {w v z : ℂ} (hWV : w ≠ v) (hW : w-z ∈ Complex.slitPlane) (hV : v-z ∈ Complex.slitPlane) :
    HasDerivAt (exponentialRationalTwoPolePrimitive δ w v)
      (Complex.exp ((δ:ℂ)*z)/((w-z)*(v-z))) z := by
  have hD (a : ℂ) (ha : a-z ∈ Complex.slitPlane) :
      HasDerivAt (fun z : ℂ => Complex.exp ((δ:ℂ)*a)*exponentialLogPrimitive ((δ:ℂ)*(a-z)))
        (-Complex.exp ((δ:ℂ)*z)/(a-z)) z := by
    have h := ((hasDerivAt_exponentialLogPrimitive (pos_real_mul_mem_slitPlane hδ ha)).comp z
      (((hasDerivAt_id z).const_sub a).const_mul (δ:ℂ))).const_mul (Complex.exp ((δ:ℂ)*a))
    refine h.congr_deriv ?_
    have hExp : Complex.exp ((δ:ℂ)*a)*Complex.exp (-((δ:ℂ)*(a-z)))=
        Complex.exp ((δ:ℂ)*z) := by
      rw [←Complex.exp_add]
      congr 1
      ring
    rw [← hExp]
    field_simp [Complex.slitPlane_ne_zero ha,Complex.ofReal_ne_zero.mpr hδ.ne']
  have h := ((hD w hW).sub (hD v hV)).div_const (w-v)
  refine h.congr_deriv ?_
  field_simp [Complex.slitPlane_ne_zero hW,Complex.slitPlane_ne_zero hV,sub_ne_zero.mpr hWV]
  ring

theorem DysonContourArc.exponential_twoPole_integral_eq_endpoints
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (γ : DysonContourArc a b) (w v : ℂ) (hWV : w ≠ v)
    (hW : ∀ r ∈ Icc a b,w-γ.path r ∈ Complex.slitPlane)
    (hV : ∀ r ∈ Icc a b,v-γ.path r ∈ Complex.slitPlane) :
    γ.integral (fun z => Complex.exp ((δ:ℂ)*z)/((w-z)*(v-z)))=
      exponentialRationalTwoPolePrimitive δ w v (γ.path b)-
        exponentialRationalTwoPolePrimitive δ w v (γ.path a) := by
  apply γ.integral_eq_sub_of_primitive hab
  · rintro z ⟨r,hr,rfl⟩
    exact hasDerivAt_exponentialRationalTwoPolePrimitive hδ hWV (hW r hr) (hV r hr)
  · apply (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
    rintro z ⟨r,hr,rfl⟩
    exact mul_ne_zero (Complex.slitPlane_ne_zero (hW r hr)) (Complex.slitPlane_ne_zero (hV r hr))

theorem norm_exponentialLogPrimitive_sub_le_of_re_ge_one {z w : ℂ}
    (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) :
    ‖exponentialLogPrimitive z-exponentialLogPrimitive w‖ ≤ ‖z-w‖ := by
  have hD (a : ℂ) (ha : 1 ≤ a.re) := hasDerivAt_exponentialLogPrimitive
    (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith only [ha] : 0 < a.re)))
  have hBound (a : ℂ) (ha : 1 ≤ a.re) : ‖Complex.exp (-a)/a‖ ≤ 1 := by
    rw [norm_div,Complex.norm_exp,Complex.neg_re]
    have hNorm : 1 ≤ ‖a‖ := ha.trans (Complex.re_le_norm _)
    have hExp : Real.exp (-a.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ha])
    apply (div_le_one (by linarith only [hNorm] : 0 < ‖a‖)).mpr
    exact hExp.trans hNorm
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hD a ha).hasDerivWithinAt) hBound (convex_halfSpace_re_ge 1) hw hz
  simpa only [one_mul] using h

theorem tendsto_exponentialArmLogCut_zero_of_left_height
    {α : Type*} {F : Filter α} (Z : α → ℂ) {δ : ℝ} (hδ : 0 < δ) (w v : ℂ)
    (hRe : Tendsto (fun q => (Z q).re) F atBot)
    (hHeight : Tendsto (fun q => (Z q).im) F (𝓝 0)) :
    Tendsto (fun q => exponentialArmLogCut δ w v (Z q)) F (𝓝 0) := by
  have hPiece (a : ℂ) : Tendsto (fun q => exponentialLogPrimitive ((δ:ℂ)*(a-Z q))-
      exponentialLogPrimitive ((δ:ℂ)*(a-conj (Z q)))) F (𝓝 0) := by
    have hReA : Tendsto (fun q => δ*(a.re-(Z q).re)) F atTop := by
      apply tendsto_atTop.mpr
      intro C
      filter_upwards [(tendsto_atBot.mp hRe) (a.re-C/δ)] with q hq
      have h := mul_le_mul_of_nonneg_left hq hδ.le
      have hCancel : δ*(C/δ)=C := mul_div_cancel₀ C hδ.ne'
      nlinarith only [h,hCancel]
    apply squeeze_zero_norm' (a:=fun q => 2*δ*|(Z q).im|)
    · filter_upwards [hReA.eventually_ge_atTop 1] with q hq
      have hR : 1 ≤ (((δ:ℂ)*(a-Z q))).re := by
        simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re] using hq
      have hRStar : 1 ≤ (((δ:ℂ)*(a-conj (Z q)))).re := by
        simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
          Complex.sub_re,Complex.conj_re] using hq
      have h := norm_exponentialLogPrimitive_sub_le_of_re_ge_one hR hRStar
      have hArg : (δ:ℂ)*(a-Z q)-(δ:ℂ)*(a-conj (Z q))=(δ:ℂ)*(conj (Z q)-Z q) := by ring
      rw [hArg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ] at h
      have hNorm : ‖conj (Z q)-Z q‖=2*|(Z q).im| := by
        have hEq : conj (Z q)-Z q=((-2*(Z q).im:ℝ):ℂ)*I := by
          apply Complex.ext
          · simp [Complex.mul_re]
          · simp only [Complex.sub_im,Complex.conj_im,Complex.mul_im,Complex.ofReal_re,
              Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
            ring
        rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_mul]
        norm_num
      rw [hNorm] at h
      exact h.trans_eq (by ring)
    · simpa only [abs_zero,mul_zero] using hHeight.abs.const_mul (2*δ)
  simpa only [exponentialArmLogCut,mul_zero,sub_zero] using
    ((hPiece w).const_mul (Complex.exp ((δ:ℂ)*w))).sub
      ((hPiece v).const_mul (Complex.exp ((δ:ℂ)*v)))

theorem DysonContourArc.reflected_exponential_twoPole_integral_eq_cuts
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (γ : DysonContourArc a b) (w v : ℂ) (hWV : w ≠ v)
    (hW : ∀ r ∈ Icc a b,w-γ.path r ∈ Complex.slitPlane)
    (hV : ∀ r ∈ Icc a b,v-γ.path r ∈ Complex.slitPlane)
    (hWStar : ∀ r ∈ Icc a b,w-conj (γ.path r) ∈ Complex.slitPlane)
    (hVStar : ∀ r ∈ Icc a b,v-conj (γ.path r) ∈ Complex.slitPlane) :
    γ.integral (fun z => Complex.exp ((δ:ℂ)*z)/((w-z)*(v-z)))-
        γ.conjugate.integral (fun z => Complex.exp ((δ:ℂ)*z)/((w-z)*(v-z)))=
      (exponentialArmLogCut δ w v (γ.path b)-exponentialArmLogCut δ w v (γ.path a))/(w-v) := by
  rw [γ.exponential_twoPole_integral_eq_endpoints hab hδ w v hWV hW hV,
    γ.conjugate.exponential_twoPole_integral_eq_endpoints hab hδ w v hWV hWStar hVStar]
  dsimp only [DysonContourArc.conjugate,exponentialRationalTwoPolePrimitive,exponentialArmLogCut]
  ring

theorem tendsto_left_arm_reflected_exponential_twoPole_integral
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun s => (Z s).re) atBot atBot)
    (hHeight : Tendsto (fun s => (Z s).im) atBot (𝓝 0)) (a : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (w v : ℂ) (hWV : w ≠ v) (hw : 0 < w.im) (hv : 0 < v.im)
    (hUpper : ∀ s,0 < (Z s).im)
    (hW : ∀ s,s ≤ a → w-Z s ∈ Complex.slitPlane)
    (hV : ∀ s,s ≤ a → v-Z s ∈ Complex.slitPlane) :
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc Z hDiff hVel (-R) a
      γ.integral (fun z => Complex.exp ((δ:ℂ)*z)/((w-z)*(v-z)))-
        γ.conjugate.integral (fun z => Complex.exp ((δ:ℂ)*z)/((w-z)*(v-z)))) atTop
      (𝓝 (exponentialArmLogCut δ w v (Z a)/(w-v))) := by
  have hRemote := tendsto_exponentialArmLogCut_zero_of_left_height (fun R : ℝ => Z (-R)) hδ w v
    (hRe.comp tendsto_neg_atTop_atBot) (hHeight.comp tendsto_neg_atTop_atBot)
  have hLim : Tendsto (fun R : ℝ =>
      (exponentialArmLogCut δ w v (Z a)-exponentialArmLogCut δ w v (Z (-R)))/(w-v)) atTop
      (𝓝 (exponentialArmLogCut δ w v (Z a)/(w-v))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hRemote).div_const (w-v)
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop (-a)] with R hR
  have hOrder : -R ≤ a := by linarith only [hR]
  apply Eq.symm
  apply (c1DysonContourArc Z hDiff hVel (-R) a).reflected_exponential_twoPole_integral_eq_cuts
    hOrder hδ w v hWV (fun s hs => hW s hs.2) (fun s hs => hV s hs.2)
  · intro s hs
    apply Complex.mem_slitPlane_iff.mpr
    right
    have hPos : 0 < (w-conj (Z s)).im := by
      simp only [Complex.sub_im,Complex.conj_im]
      linarith only [hw,hUpper s]
    exact hPos.ne'
  · intro s hs
    apply Complex.mem_slitPlane_iff.mpr
    right
    have hPos : 0 < (v-conj (Z s)).im := by
      simp only [Complex.sub_im,Complex.conj_im]
      linarith only [hv,hUpper s]
    exact hPos.ne'

end
end AggarwalHuang
