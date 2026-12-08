import AggarwalHuang.VerticalPoleIntegral

/-!
# Shifting a vertical contour through a second-order pole
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology

noncomputable section

private def linePoint (u v : ℝ) : ℂ := (u:ℂ)+(v:ℂ)*I

@[simp] private theorem linePoint_re (u v : ℝ) : (linePoint u v).re = u := by
  simp [linePoint,Complex.add_re,Complex.mul_re]

@[simp] private theorem linePoint_im (u v : ℝ) : (linePoint u v).im = v := by
  simp [linePoint,Complex.add_im,Complex.mul_im]

private theorem linePoint_sub (u v : ℝ) (z : ℂ) :
    linePoint u v-z = ((u-z.re:ℝ):ℂ)+((v-z.im:ℝ):ℂ)*I := by
  apply Complex.ext <;>
    simp [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

private theorem abs_re_sub_le_norm (u v : ℝ) (z : ℂ) :
    |u-z.re| ≤ ‖linePoint u v-z‖ := by
  simpa only [Complex.sub_re,linePoint_re] using Complex.abs_re_le_norm (linePoint u v-z)

private theorem abs_im_sub_le_norm (u v : ℝ) (z : ℂ) :
    |v-z.im| ≤ ‖linePoint u v-z‖ := by
  simpa only [Complex.sub_im,linePoint_im] using Complex.abs_im_le_norm (linePoint u v-z)

theorem differentiable_dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    Differentiable ℂ (dslope f z) :=
  differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s:=univ) (by simp)).mpr hf.differentiableOn)

theorem second_dslope_decomposition (f : ℂ → ℂ) (z w : ℂ) (hw : w ≠ z) :
    f w/(w-z)^2 = dslope (dslope f z) z w + deriv f z*(w-z)⁻¹+f z*((w-z)^2)⁻¹ := by
  rw [dslope_of_ne _ hw,slope_def_field,dslope_same,dslope_of_ne _ hw,slope_def_field]
  field_simp [sub_ne_zero.mpr hw]
  ring

theorem tendsto_vertical_coord_pos (e : ℝ) :
    Tendsto (fun n : ℕ => e+(n:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (b-e)] with n hn
  linarith

theorem tendsto_vertical_coord_neg (e : ℝ) :
    Tendsto (fun n : ℕ => e-(n:ℝ)) atTop atBot := by
  apply tendsto_atBot.2
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (e-b)] with n hn
  linarith

private theorem tendsto_rectangle_caps {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (b c : ℝ) (lo hi : ℕ → ℝ)
    (hLow : Tendsto (fun n => ∫ u : ℝ in b..c, f (linePoint u (lo n))) atTop (𝓝 0))
    (hUp : Tendsto (fun n => ∫ u : ℝ in b..c, f (linePoint u (hi n))) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ v : ℝ in lo n..hi n, f (linePoint c v)) -
      ∫ v : ℝ in lo n..hi n, f (linePoint b v)) atTop (𝓝 0) := by
  have hEq (n : ℕ) :
      (∫ v : ℝ in lo n..hi n, f (linePoint c v)) -
        (∫ v : ℝ in lo n..hi n, f (linePoint b v)) =
      (-I)*((∫ u : ℝ in b..c, f (linePoint u (hi n))) -
        ∫ u : ℝ in b..c, f (linePoint u (lo n))) := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f
      (linePoint b (lo n)) (linePoint c (hi n)) hf.differentiableOn
    simp only [linePoint_re,linePoint_im,smul_eq_mul] at h
    apply mul_left_cancel₀ I_ne_zero
    rw [← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]
    unfold linePoint
    linear_combination h
  simp_rw [hEq]
  simpa only [sub_self,mul_zero] using (hUp.sub hLow).const_mul (-I)

/-- Shifting a vertical integral of an entire numerator over a squared
pole picks up the derivative of the numerator. The formula is for
integration in the real vertical coordinate. -/
theorem integral_vertical_doublePole_sub_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (b c : ℝ) (z : ℂ) (hb : b ≠ z.re) (hc : z.re < c)
    {g : ℝ → ℝ} (hgi : Integrable g)
    (hNeg : Tendsto g atBot (𝓝 0)) (hPos : Tendsto g atTop (𝓝 0))
    (hBound : ∀ u ∈ [[b,c]], ∀ v : ℝ, ‖f (linePoint u v)‖ ≤ g v) :
    (∫ v : ℝ, f (linePoint c v)/(linePoint c v-z)^2) -
      (∫ v : ℝ, f (linePoint b v)/(linePoint b v-z)^2) =
      if b < z.re then ((2*Real.pi:ℝ):ℂ)*deriv f z else 0 := by
  let G := dslope (dslope f z) z
  let lo (n : ℕ) := z.im-(n:ℝ)
  let hi (n : ℕ) := z.im+(n:ℝ)
  have hG : Differentiable ℂ G :=
    differentiable_dslope_entire (differentiable_dslope_entire hf z) z
  have hlo : Tendsto lo atTop atBot := tendsto_vertical_coord_neg z.im
  have hhi : Tendsto hi atTop atTop := tendsto_vertical_coord_pos z.im
  have hNatInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hCapAt (u v : ℝ) (hu : u ∈ [[b,c]]) (n : ℕ)
      (hn : 1≤n) (hv : |v-z.im|=(n:ℝ)) :
      ‖G (linePoint u v)‖ ≤ g v + ‖deriv f z‖*(n:ℝ)⁻¹ + ‖f z‖*((n:ℝ)⁻¹)^2 := by
    let W := linePoint u v
    have hN : (n:ℝ) ≤ ‖W-z‖ := hv ▸ abs_im_sub_le_norm u v z
    have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hNe : W ≠ z := by
      intro he
      simp only [he,sub_self,norm_zero] at hN
      linarith
    have hN' : 0 < (n:ℝ) := by linarith
    have hInv : ‖W-z‖⁻¹ ≤ (n:ℝ)⁻¹ := inv_anti₀ hN' hN
    have hg' : 0 ≤ g v := (norm_nonneg _).trans (hBound u hu v)
    have hFv : ‖f W/(W-z)^2‖ ≤ g v := by
      rw [norm_div,norm_pow]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ (hn'.trans hN))).trans (hBound u hu v)
    have hF' : ‖deriv f z*(W-z)⁻¹‖ ≤ ‖deriv f z‖*(n:ℝ)⁻¹ := by
      rw [norm_mul,norm_inv]
      gcongr
    have hF0 : ‖f z*((W-z)^2)⁻¹‖ ≤ ‖f z‖*((n:ℝ)⁻¹)^2 := by
      rw [norm_mul,norm_inv,norm_pow,← inv_pow]
      gcongr
    have he : G W = f W/(W-z)^2 - deriv f z*(W-z)⁻¹ - f z*((W-z)^2)⁻¹ := by
      have h := second_dslope_decomposition f z W hNe
      dsimp only [G]
      linear_combination -h
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hFv hF')) hF0)
  have hCap (q : ℕ → ℝ) (hq : ∀ n, |q n-z.im|=(n:ℝ))
      (hzero : Tendsto (g ∘ q) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ u : ℝ in b..c, G (linePoint u (q n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n : ℕ =>
      (g (q n)+‖deriv f z‖*(n:ℝ)⁻¹+‖f z‖*((n:ℝ)⁻¹)^2)*|c-b|)
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
        hCapAt u (q n) (uIoc_subset_uIcc hu) n hn (hq n)
    · simpa only [Function.comp_apply,mul_zero,zero_mul,zero_add,zero_pow (by decide : 2 ≠ 0)] using
        ((hzero.add (hNatInv.const_mul ‖deriv f z‖)).add
          ((hNatInv.pow 2).const_mul ‖f z‖)).mul_const |c-b|
  have hL := hCap lo (fun n => by
    dsimp only [lo]
    rw [show z.im-(n:ℝ)-z.im= -(n:ℝ) by ring,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)])
    (hNeg.comp hlo)
  have hU := hCap hi (fun n => by
    dsimp only [hi]
    rw [show z.im+(n:ℝ)-z.im=(n:ℝ) by ring,abs_of_nonneg (Nat.cast_nonneg _)])
    (hPos.comp hhi)
  have hGZero := tendsto_rectangle_caps hG b c lo hi hL hU
  let V (u : ℝ) (v : ℝ) := f (linePoint u v)/(linePoint u v-z)^2
  let P (u : ℝ) (v : ℝ) := (linePoint u v-z)⁻¹
  let Q (u : ℝ) (v : ℝ) := ((linePoint u v-z)^2)⁻¹
  let sgn (u : ℝ) := ((if 0<u-z.re then Real.pi else -Real.pi:ℝ):ℂ)
  have hInt (u : ℝ) (hu : u∈[[b,c]]) (hne : u ≠ z.re) :
      Tendsto (fun n => (∫ v : ℝ in lo n..hi n, V u v) -
        deriv f z*(∫ v : ℝ in lo n..hi n, P u v) -
        f z*(∫ v : ℝ in lo n..hi n, Q u v)) atTop
        (𝓝 ((∫ v : ℝ, V u v)-deriv f z*sgn u)) := by
    have hne' (v : ℝ) : linePoint u v-z ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      exact hne (by simpa only [linePoint_re] using congrArg Complex.re he)
    have hCont : Continuous (linePoint u) := by unfold linePoint; fun_prop
    have hV : Continuous (V u) := by
      unfold V
      exact (hf.continuous.comp hCont).div ((hCont.sub continuous_const).pow 2)
        (fun v => pow_ne_zero 2 (hne' v))
    have hVi : Integrable (V u) := by
      apply (hgi.div_const (|u-z.re|^2)).mono' hV.aestronglyMeasurable
      filter_upwards [] with v
      dsimp only [V]
      rw [norm_div,norm_pow]
      exact div_le_div₀ ((norm_nonneg _).trans (hBound u hu v)) (hBound u hu v)
        (sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
        (pow_le_pow_left₀ (abs_nonneg _) (abs_re_sub_le_norm u v z) 2)
    have hFv := intervalIntegral_tendsto_integral hVi hlo hhi
    have hP : Tendsto (fun n => ∫ v : ℝ in lo n..hi n, P u v) atTop (𝓝 (sgn u)) := by
      simpa only [P,lo,hi,sgn,linePoint_sub] using
        tendsto_centered_vertical_inv_integral (u-z.re) z.im (sub_ne_zero.mpr hne)
    have hQ : Tendsto (fun n => ∫ v : ℝ in lo n..hi n, Q u v) atTop (𝓝 0) := by
      simpa only [Q,lo,hi,linePoint_sub] using
        tendsto_centered_vertical_inv_sq_integral (u-z.re) z.im (sub_ne_zero.mpr hne)
    simpa only [mul_zero,sub_zero] using
      (hFv.sub (hP.const_mul (deriv f z))).sub (hQ.const_mul (f z))
  have hFinite (u : ℝ) (hne : u ≠ z.re) (n : ℕ) :
      (∫ v : ℝ in lo n..hi n, G (linePoint u v)) =
      (∫ v : ℝ in lo n..hi n, V u v) -
        deriv f z*(∫ v : ℝ in lo n..hi n, P u v) -
        f z*(∫ v : ℝ in lo n..hi n, Q u v) := by
    have hne' (v : ℝ) : linePoint u v ≠ z := by
      intro he
      exact hne (by simpa only [linePoint_re] using congrArg Complex.re he)
    have hCont : Continuous (linePoint u) := by unfold linePoint; fun_prop
    have hP : Continuous (P u) :=
      (hCont.sub continuous_const).inv₀ (fun v => sub_ne_zero.mpr (hne' v))
    have hQ : Continuous (Q u) :=
      ((hCont.sub continuous_const).pow 2).inv₀ (fun v => pow_ne_zero _ (sub_ne_zero.mpr (hne' v)))
    have hV : Continuous (V u) := by
      exact (hf.continuous.comp hCont).div ((hCont.sub continuous_const).pow 2)
        (fun v => pow_ne_zero _ (sub_ne_zero.mpr (hne' v)))
    have hEq (v : ℝ) : G (linePoint u v) = V u v - deriv f z*P u v - f z*Q u v := by
      have h := second_dslope_decomposition f z (linePoint u v) (hne' v)
      dsimp only [G,V,P,Q]
      linear_combination -h
    have hDerivP : Continuous (fun v => deriv f z*P u v) := continuous_const.mul hP
    have hBaseQ : Continuous (fun v => f z*Q u v) := continuous_const.mul hQ
    simp_rw [hEq]
    have hVD : Continuous (fun v => V u v - deriv f z * P u v) := hV.sub hDerivP
    rw [intervalIntegral.integral_sub (hVD.intervalIntegrable _ _)
      (hBaseQ.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hV.intervalIntegrable _ _)
        (hDerivP.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hR := hInt c right_mem_uIcc hc.ne'
  have hB := hInt b left_mem_uIcc hb
  have hLim := hR.sub hB
  simp_rw [hFinite c hc.ne',hFinite b hb] at hGZero
  have hEq := tendsto_nhds_unique hLim hGZero
  have hs : sgn c = (Real.pi:ℂ) := by simp [sgn,hc]
  rw [hs] at hEq
  change (∫ v : ℝ, V c v) - (∫ v : ℝ, V b v) = _
  by_cases hr : b<z.re
  · rw [if_pos hr]
    have hs' : sgn b = ((-Real.pi:ℝ):ℂ) := by simp [sgn,hr.not_gt]
    rw [hs',Complex.ofReal_neg] at hEq
    push_cast
    linear_combination hEq
  · rw [if_neg hr]
    have hs' : sgn b = (Real.pi:ℂ) := by simp [sgn,lt_of_le_of_ne (le_of_not_gt hr) hb.symm]
    rw [hs'] at hEq
    linear_combination hEq

/-- The vertical contour shift for the Gaussian inverse heat numerator. -/
theorem integral_gaussianInverseHeatIntegrand_doublePole_sub_eq (p : Polynomial ℂ)
    {t : ℝ} (ht : 0<t) (y b c : ℝ) (z : ℂ) (hb : b ≠ z.re) (hc : z.re<c) :
    (∫ v : ℝ, gaussianInverseHeatIntegrand p t y ((c:ℂ)+(v:ℂ)*I)/
      (((c:ℂ)+(v:ℂ)*I)-z)^2) -
    (∫ v : ℝ, gaussianInverseHeatIntegrand p t y ((b:ℂ)+(v:ℂ)*I)/
      (((b:ℂ)+(v:ℂ)*I)-z)^2) =
    if b<z.re then ((2*Real.pi:ℝ):ℂ)*deriv (gaussianInverseHeatIntegrand p t y) z else 0 := by
  obtain ⟨g,hgi,hNeg,hPos,hBound⟩ := exists_gaussianInverseHeatIntegrand_strip_bound p ht y b c
  apply integral_vertical_doublePole_sub_eq _ b c z hb hc hgi hNeg hPos hBound
  unfold gaussianInverseHeatIntegrand
  have hp : Differentiable ℂ (fun w : ℂ => p.eval w) := p.differentiable
  fun_prop

end
end AggarwalHuang
