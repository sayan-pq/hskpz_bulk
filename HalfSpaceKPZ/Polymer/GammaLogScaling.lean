module

public import HalfSpaceKPZ.Polymer.GammaLogApproximation
import HalfSpaceKPZ.Probability.L2Tensor

/-! # Drift and variance scaling of a gamma logarithm -/

public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- At large shape the scaled expected normalized log is `-1/2`. -/
theorem tendsto_gamma_log_relative_mean :
    Tendsto (fun a : ℝ ↦ a * ∫ x : ℝ, log (x/a) ∂gammaMeasure a 1) atTop (𝓝 (-1/2)) := by
  have hzero : Tendsto (fun a : ℝ ↦ 24 / sqrt a) atTop (𝓝 0) :=
    tendsto_sqrt_atTop.const_div_atTop 24
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hzero)
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with a ha
  have hp : 0 < a := by linarith
  have h := mul_le_mul_of_nonneg_left (integral_gamma_log_relative_drift_bound ha).2 hp.le
  rw [Real.dist_eq]
  have he : a * (∫ x : ℝ, log (x/a) ∂gammaMeasure a 1) - (-1/2) =
      a * ((∫ x : ℝ, log (x/a) ∂gammaMeasure a 1) + 1/(2*a)) := by
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg hp.le]
  exact h.trans_eq (by field_simp)

/-- The normalized logarithm is square-integrable, as is its linear
approximation, for shapes larger than two. -/
theorem memLp_gamma_log_relative {a : ℝ} (ha : 2 < a) :
    MemLp (fun x : ℝ ↦ log (x/a)) 2 (gammaMeasure a 1) := by
  have ha₀ : 0 < a := by linarith
  have hu : MemLp (fun x : ℝ ↦ x/a-1) 2 (gammaMeasure a 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (gamma_relative_deviation_moments ha₀).2.1
  have hr : MemLp (fun x : ℝ ↦ log (x/a) - (x/a-1)) 2 (gammaMeasure a 1) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (integral_gamma_log_relative_error_sq ha).1
  exact (hr.add hu).ae_eq (Eventually.of_forall fun x ↦ sub_add_cancel _ _)

private theorem gamma_log_relative_second_sqrt_bound {a : ℝ} (ha : 2 < a) :
    |sqrt (a * ∫ x : ℝ, (log (x/a))^2 ∂gammaMeasure a 1) - 1| ≤
      sqrt ((3*a+2)/((a-1)*(a-2))) := by
  let μ := gammaMeasure a 1
  have ha₀ : 0 < a := by linarith
  let u (x : ℝ) := sqrt a * (x/a-1)
  let v (x : ℝ) := sqrt a * log (x/a)
  have hu : MemLp u 2 μ := ((memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (gamma_relative_deviation_moments ha₀).2.1).const_mul _
  have hv : MemLp v 2 μ := (memLp_gamma_log_relative ha).const_mul _
  let U := hu.toLp u
  let V := hv.toLp v
  have hU : ‖U‖ = 1 := by
    have he : ‖U‖^2 = 1 := by
      rw [norm_sq_L2_eq_integral_sq, integral_congr_ae (hu.coeFn_toLp.mono fun x hx ↦ by rw [hx])]
      simp_rw [u,mul_pow,Real.sq_sqrt ha₀.le]
      rw [integral_const_mul, integral_gamma_relative_deviation_sq ha₀]
      field_simp
    nlinarith [norm_nonneg U]
  have hV : ‖V‖ = sqrt (a * ∫ x : ℝ, (log (x/a))^2 ∂μ) := by
    calc
      _ = sqrt (‖V‖^2) := (sqrt_sq (norm_nonneg V)).symm
      _ = _ := by
        rw [norm_sq_L2_eq_integral_sq, integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ by rw [hx])]
        simp_rw [v,mul_pow,Real.sq_sqrt ha₀.le,integral_const_mul]
  have hVU : ‖V-U‖^2 ≤ (3*a+2)/((a-1)*(a-2)) := by
    rw [norm_sq_L2_eq_integral_sq]
    have he : (fun x ↦ (V-U) x ^ 2) =ᵐ[μ] fun x ↦ (v x - u x)^2 := by
      filter_upwards [Lp.coeFn_sub V U, hv.coeFn_toLp, hu.coeFn_toLp] with x hx hvx hux
      change V x = v x at hvx
      change U x = u x at hux
      simp only [Pi.sub_apply] at hx
      rw [hx,hvx,hux]
    rw [integral_congr_ae he]
    have hs (x : ℝ) : (v x - u x)^2 = a*(log (x/a)-(x/a-1))^2 := by
      rw [show v x - u x = sqrt a * (log (x/a) - (x/a-1)) by simp only [v,u,mul_sub],
        mul_pow,Real.sq_sqrt ha₀.le]
    simp_rw [hs]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_gamma_log_relative_error_sq ha).2 ha₀.le).trans_eq (by
      field_simp [(by linarith : a-1 ≠ 0), (by linarith : a-2 ≠ 0)])
  have h : |‖V‖ - ‖U‖| ≤ ‖V-U‖ := by
    rw [← Real.dist_eq]
    exact dist_norm_norm_le V U
  rw [hV,hU] at h
  exact h.trans (Real.le_sqrt_of_sq_le hVU)

theorem tendsto_gamma_log_relative_second :
    Tendsto (fun a : ℝ ↦ a * ∫ x : ℝ, (log (x/a))^2 ∂gammaMeasure a 1) atTop (𝓝 1) := by
  have hzero : Tendsto (fun a : ℝ ↦ sqrt (16/a)) atTop (𝓝 0) := by
    have ht : Tendsto (fun a : ℝ ↦ 16/a) atTop (𝓝 0) := tendsto_id.const_div_atTop _
    simpa only [Function.comp_def, sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hs : Tendsto (fun a : ℝ ↦ sqrt (a * ∫ x : ℝ, (log (x/a))^2 ∂gammaMeasure a 1)) atTop (𝓝 1) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hzero)
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with a ha
    rw [Real.dist_eq]
    refine (gamma_log_relative_second_sqrt_bound (by linarith)).trans (Real.sqrt_le_sqrt ?_)
    have hlo : a^2/4 ≤ (a-1)*(a-2) := by
      have h : a/2*(a/2) ≤ (a-1)*(a-2) := by gcongr <;> linarith
      nlinarith
    calc
      _ ≤ (4*a)/(a^2/4) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hlo
      _ = 16/a := by field_simp; norm_num
  have hs₂ := hs.pow 2
  refine (show Tendsto (fun a : ℝ ↦ (sqrt (a * ∫ x : ℝ, (log (x/a))^2 ∂gammaMeasure a 1))^2)
    atTop (𝓝 1) by simpa only [one_pow] using hs₂).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  exact Real.sq_sqrt (mul_nonneg ha (integral_nonneg fun _ ↦ sq_nonneg _))

/-- The limiting variance per unit gamma shape of the normalized log is one. -/
theorem tendsto_gamma_log_relative_variance :
    Tendsto (fun a : ℝ ↦ a * variance (fun x : ℝ ↦ log (x/a)) (gammaMeasure a 1)) atTop (𝓝 1) := by
  have hsmall : Tendsto
      (fun a : ℝ ↦ ((a * ∫ x : ℝ, log (x/a) ∂gammaMeasure a 1)^2)/a) atTop (𝓝 0) := by
    have h := (tendsto_gamma_log_relative_mean.pow 2).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa only [div_eq_mul_inv, mul_zero] using h
  have h := tendsto_gamma_log_relative_second.sub hsmall
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
  have ha₀ : 0 < a := by linarith
  let _ := isProbabilityMeasure_gammaMeasure ha₀ zero_lt_one
  rw [variance_eq_sub (memLp_gamma_log_relative ha)]
  simp only [Pi.pow_apply]
  let e := ∫ x : ℝ, log (x/a) ∂gammaMeasure a 1
  let m := ∫ x : ℝ, (log (x/a))^2 ∂gammaMeasure a 1
  change a*m - (a*e)^2/a = a * (m - e^2)
  field_simp

/-- A uniform fourth-moment bound for gamma logarithms on the diffusive
scale, including contributions from the lower tail of the gamma density. -/
theorem integral_gamma_log_relative_fourth_le {a : ℝ} (ha : 8 ≤ a) :
    Integrable (fun x : ℝ ↦ (log (x/a))^4) (gammaMeasure a 1) ∧
    (∫ x : ℝ, (log (x/a))^4 ∂gammaMeasure a 1) ≤ 200/a^2 := by
  have ha₀ : 0 < a := by linarith
  let u (x : ℝ) := x/a-1
  let v (x : ℝ) := a*x⁻¹-1
  obtain ⟨hu,hE⟩ := integral_gamma_relative_deviation_fourth ha₀
  obtain ⟨hv,hV⟩ := integral_gamma_inverse_relative_deviation_fourth (by linarith : 4 < a)
  have hg : Integrable (fun x ↦ (u x)^4 + (v x)^4) (gammaMeasure a 1) := hu.add hv
  have he : ∀ᵐ x ∂gammaMeasure a 1, (log (x/a))^4 ≤ (u x)^4 + (v x)^4 := by
    filter_upwards [gammaMeasure_ae_pos a] with x hx
    have hz : 0 < x/a := div_pos hx ha₀
    by_cases h : 1 ≤ x/a
    · have h₁ : 0 ≤ log (x/a) := log_nonneg h
      have h₂ : log (x/a) ≤ u x := log_le_sub_one_of_pos hz
      exact (pow_le_pow_left₀ h₁ h₂ 4).trans (le_add_of_nonneg_right (by positivity))
    · have h₁ : 0 ≤ -log (x/a) := neg_nonneg.mpr (log_nonpos hz.le (le_of_not_ge h))
      have h₂ : -log (x/a) ≤ v x := by
        have h₃ := one_sub_inv_le_log_of_pos hz
        have hi : (x/a)⁻¹ = a*x⁻¹ := by rw [inv_div,div_eq_mul_inv]
        rw [hi] at h₃
        unfold v
        linarith
      have hpow := pow_le_pow_left₀ h₁ h₂ 4
      rw [neg_pow,show (-1 : ℝ)^4 = 1 by norm_num, one_mul] at hpow
      exact hpow.trans (le_add_of_nonneg_left (by positivity))
  have hm : Measurable (fun x : ℝ ↦ (log (x/a))^4) := ((measurable_id.div_const a).log).pow_const 4
  have hi : Integrable (fun x : ℝ ↦ (log (x/a))^4) (gammaMeasure a 1) :=
    hg.mono' hm.aestronglyMeasurable (he.mono fun _ hh ↦ by rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨hi,(integral_mono_ae hi hg he).trans ?_⟩
  rw [integral_add hu hv, hE,hV]
  have hfirst : (3*a+6)/a^3 ≤ 4/a^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ a-6 by linarith) (sq_nonneg a)]
  have hden : a^4/16 ≤ (a-1)*(a-2)*(a-3)*(a-4) := by
    have h₁ : 0 ≤ a-1 := by linarith
    have h₂ : 0 ≤ a-2 := by linarith
    have h₃ : 0 ≤ a-3 := by linarith
    have h₄ : 0 ≤ a-4 := by linarith
    have h : (a/2)*(a/2)*(a/2)*(a/2) ≤ (a-1)*(a-2)*(a-3)*(a-4) := by gcongr <;> linarith
    nlinarith
  have hnum : 3*a^2+46*a+24 ≤ 10*a^2 := by
    nlinarith [mul_nonneg (show 0 ≤ a-8 by linarith) (show 0 ≤ 7*a+10 by positivity)]
  have hlast : (3*a^2+46*a+24)/((a-1)*(a-2)*(a-3)*(a-4)) ≤ 160/a^2 := by
    calc
      _ ≤ (10*a^2)/(a^4/16) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = _ := by field_simp; norm_num
  refine (add_le_add hfirst hlast).trans ?_
  have hn := sq_pos_of_pos ha₀
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) hn.le

private theorem sub_pow_four_le (x y : ℝ) : (x-y)^4 ≤ 8*(x^4+y^4) := by
  have h₁ : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  nlinarith [sq_nonneg (x^2-y^2)]

/-- The standardized normalized gamma logarithm. -/
@[expose] noncomputable def standardizedGammaRelativeLog (a x : ℝ) : ℝ :=
  let f (y : ℝ) := log (y/a)
  let μ := gammaMeasure a 1
  (f x - ∫ y, f y ∂μ) / sqrt (variance f μ)

/-- Standardization gives the unit-variance and uniform fourth-moment
hypotheses for the triangular array of log-gamma row increments. -/
theorem eventually_standardizedGammaRelativeLog_moments :
    ∀ᶠ a : ℝ in atTop,
      let μ := gammaMeasure a 1
      let X := standardizedGammaRelativeLog a
      Integrable (fun x ↦ X x ^4) μ ∧ (∫ x, X x ^4 ∂μ) ≤ 6500 ∧
      (∫ x, X x ∂μ) = 0 ∧ (∫ x, X x ^2 ∂μ) = 1 := by
  have hsmall := (Metric.tendsto_nhds.mp tendsto_gamma_log_relative_mean)
    (1/2) (by norm_num)
  have hvar := tendsto_gamma_log_relative_variance.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (8:ℝ),hsmall,hvar] with a ha he hv
  intro μ X
  let f (y : ℝ) := log (y/a)
  let m := ∫ y, f y ∂μ
  let v := variance f μ
  have ha₀ : 0 < a := by linarith
  have hv' : 1/2 ≤ a*v := le_of_lt hv
  have hpos : 0 < v := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 1/2).trans_le hv') ha₀.le
  have hs := sqrt_pos.2 hpos
  let _ := isProbabilityMeasure_gammaMeasure ha₀ zero_lt_one
  have hLp : MemLp f 2 μ := memLp_gamma_log_relative (by linarith)
  have hmi : |a*m| ≤ 1 := by
    change dist (a*m) (-1/2) < 1/2 at he
    rw [Real.dist_eq] at he
    have h := abs_lt.mp he
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have hm : m^4 ≤ 1/a^2 := by
    rw [abs_mul,abs_of_nonneg ha₀.le] at hmi
    have hab : |m| ≤ 1/a := (le_div_iff₀ ha₀).mpr (by simpa [mul_comm] using hmi)
    have hp := pow_le_pow_left₀ (abs_nonneg _) hab 4
    rw [show (|m|^4) = m^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]] at hp
    have h : (1/a)^4 ≤ 1/a^2 := by
      have hb : 1/a ≤ 1 := (div_le_one ha₀).mpr (by linarith)
      have h₀ : 0 ≤ 1/a := by positivity
      have h' : (1/a)^2 ≤ 1 := by nlinarith
      calc
        _ = (1/a)^2 * (1/a)^2 := by ring
        _ ≤ (1/a)^2 * 1 := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = _ := by rw [mul_one,div_pow,one_pow]
    exact hp.trans h
  obtain ⟨hi,hfourth⟩ := integral_gamma_log_relative_fourth_le ha
  have hboundI : Integrable (fun y ↦ 8*(f y^4 + m^4)) μ := (hi.add (integrable_const _)).const_mul _
  have hsubI : Integrable (fun y ↦ (f y - m)^4) μ := by
    refine hboundI.mono' (((hLp.aemeasurable.sub aemeasurable_const).pow_const 4).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact sub_pow_four_le _ _
  have hsub : (∫ y, (f y-m)^4 ∂μ) ≤ 1608/a^2 := by
    refine (integral_mono hsubI hboundI (fun y ↦ sub_pow_four_le _ _)).trans ?_
    rw [integral_const_mul, integral_add hi (integrable_const _), integral_const,
      probReal_univ,one_smul]
    have h₁ : (∫ y, f y ^ 4 ∂μ) ≤ 200/a^2 := hfourth
    linarith only [h₁,hm,show 1608/a^2 = 8*(200/a^2+1/a^2) by ring]
  have hV : 1/(4*a^2) ≤ v^2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hv' 2
    apply (div_le_iff₀ (by positivity : 0 < 4*a^2)).mpr
    nlinarith
  have h₄ : Integrable (fun x ↦ X x ^4) μ := by
    change Integrable (fun y ↦ ((f y-m)/sqrt v)^4) μ
    simp_rw [div_pow]
    exact hsubI.div_const _
  refine ⟨h₄,?_,?_,?_⟩
  · change (∫ y, ((f y-m)/sqrt v)^4 ∂μ) ≤ _
    have hpow : (sqrt v)^4 = v^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hpos.le]
    simp_rw [div_pow,hpow]
    rw [integral_div]
    calc
      _ ≤ (1608/a^2)/(1/(4*a^2)) := div_le_div₀ (by positivity) hsub (by positivity) hV
      _ ≤ _ := by field_simp; norm_num
  · change (∫ y, (f y-m)/sqrt v ∂μ) = _
    rw [integral_div,integral_sub (hLp.integrable (by norm_num)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    change (m-m) / sqrt v = 0
    rw [sub_self, zero_div]
  · change (∫ y, ((f y-m)/sqrt v)^2 ∂μ) = _
    simp_rw [div_pow,sq_sqrt hpos.le]
    rw [integral_div, ← variance_eq_integral hLp.aemeasurable,div_self hpos.ne']

end HalfSpaceKPZ.Polymer
