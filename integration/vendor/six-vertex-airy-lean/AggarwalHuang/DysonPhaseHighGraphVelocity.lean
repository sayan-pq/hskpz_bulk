import AggarwalHuang.DysonGlobalDescentGraphData

/-!
# The high descent's height-parametric velocity tends to the vertical unit vector

At imaginary infinity the reciprocal source terms vanish. When the
real coordinate tends to the observation, the real phase gradient
tends to zero and its imaginary part diverges. The actual velocity
normalized by its imaginary component therefore tends to `I`.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem tendsto_inv_sub_real_zero_of_im_atTop {A : Type*} {l : Filter A}
    (W : A → ℂ) (hHeight : Tendsto (fun q => (W q).im) l atTop) (c : ℝ) :
    Tendsto (fun q => (W q-(c:ℂ))⁻¹) l (𝓝 0) := by
  have hNorm : Tendsto (fun q => ‖W q-(c:ℂ)‖) l atTop := by
    apply tendsto_atTop.mpr
    intro R
    filter_upwards [hHeight.eventually_ge_atTop R] with q hq
    have hIm := Complex.im_le_norm (W q-(c:ℂ))
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hIm
    exact hq.trans hIm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  exact tendsto_inv_atTop_zero.comp hNorm

theorem phaseGradient_limits_of_high_vertical_asymptote {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    {A : Type*} {l : Filter A} (W : A → ℂ)
    (hReal : Tendsto (fun q => (W q).re) l (𝓝 E))
    (hHeight : Tendsto (fun q => (W q).im) l atTop) :
    Tendsto (fun q => (finiteDysonPhaseGradient x t E (W q)).re) l (𝓝 0) ∧
      Tendsto (fun q => (finiteDysonPhaseGradient x t E (W q)).im) l atTop := by
  have hSum : Tendsto (fun q => ∑ i,(W q-(x i:ℂ))⁻¹) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => tendsto_inv_sub_real_zero_of_im_atTop W hHeight (x i))
  have hSumRe : Tendsto (fun q => (∑ i,(W q-(x i:ℂ))⁻¹).re) l (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp hSum
  have hSumIm : Tendsto (fun q => (∑ i,(W q-(x i:ℂ))⁻¹).im) l (𝓝 0) :=
    Complex.continuous_im.continuousAt.tendsto.comp hSum
  have hFirstRe : Tendsto (fun q => ((W q).re-E)/t) l (𝓝 0) := by
    simpa only [sub_self,zero_div] using
      (hReal.sub (tendsto_const_nhds : Tendsto (fun _ : A => E) l (𝓝 E))).div_const t
  have hRe := hFirstRe.add hSumRe
  have hIm := (hHeight.atTop_div_const ht).atTop_add hSumIm
  constructor
  · simpa only [finiteDysonPhaseGradient,Complex.add_re,Complex.div_ofReal_re,
      Complex.sub_re,Complex.ofReal_re,zero_add] using hRe
  · simpa only [finiteDysonPhaseGradient,Complex.add_im,Complex.div_ofReal_im,
      Complex.sub_im,Complex.ofReal_im,sub_zero] using hIm

theorem negative_inv_div_im_eq_re_ratio_add_I {z : ℂ} (him : z.im ≠ 0) :
    (-z⁻¹)/(((-z⁻¹).im:ℝ):ℂ)=((-z.re/z.im:ℝ):ℂ)+I := by
  have hNZ : z ≠ 0 := by intro hz; exact him (hz ▸ rfl)
  have hNS : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hNZ).ne'
  apply Complex.ext
  · simp only [Complex.div_ofReal_re,Complex.neg_re,Complex.inv_re,Complex.neg_im,Complex.inv_im,
      Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero]
    field_simp [him,hNS]
  · simp only [Complex.div_ofReal_im,Complex.neg_im,Complex.inv_im,Complex.add_im,
      Complex.ofReal_im,Complex.I_im,zero_add]
    field_simp [him,hNS]

theorem tendsto_heightNormalized_phase_descent_velocity_I {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    {A : Type*} {l : Filter A} (W : A → ℂ)
    (hReal : Tendsto (fun q => (W q).re) l (𝓝 E))
    (hHeight : Tendsto (fun q => (W q).im) l atTop) :
    Tendsto (fun q =>
      (-(deriv (finiteDysonPhase t E x) (W q))⁻¹)/
        (((-(deriv (finiteDysonPhase t E x) (W q))⁻¹).im:ℝ):ℂ)) l (𝓝 I) := by
  obtain ⟨hRe,hIm⟩ := phaseGradient_limits_of_high_vertical_asymptote x ht E W hReal hHeight
  have hRatio : Tendsto (fun q => -(finiteDysonPhaseGradient x t E (W q)).re /
      (finiteDysonPhaseGradient x t E (W q)).im) l (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,neg_zero,mul_zero] using hRe.neg.mul (tendsto_inv_atTop_zero.comp hIm)
  have hC : Tendsto (fun q => ((-(finiteDysonPhaseGradient x t E (W q)).re /
      (finiteDysonPhaseGradient x t E (W q)).im:ℝ):ℂ)+I) l (𝓝 I) := by
    simpa only [Function.comp_def,Complex.ofReal_zero,zero_add] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hRatio).add tendsto_const_nhds
  apply hC.congr'
  filter_upwards [hHeight.eventually_gt_atTop 0,hIm.eventually_gt_atTop 0] with q hq hD
  rw [deriv_finiteDysonPhase_eq_phaseGradient_upper x ht E hq,
    negative_inv_div_im_eq_re_ratio_add_I hD.ne']

theorem norm_heightNormalized_phase_descent_velocity_eventually_le_two {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    {A : Type*} {l : Filter A} (W : A → ℂ)
    (hReal : Tendsto (fun q => (W q).re) l (𝓝 E))
    (hHeight : Tendsto (fun q => (W q).im) l atTop) :
    ∀ᶠ q in l,‖(-(deriv (finiteDysonPhase t E x) (W q))⁻¹)/
      (((-(deriv (finiteDysonPhase t E x) (W q))⁻¹).im:ℝ):ℂ)‖ ≤ 2 := by
  have h := (tendsto_heightNormalized_phase_descent_velocity_I x ht E W hReal hHeight).norm
  rw [Complex.norm_I] at h
  exact (h.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2))).mono fun _ hq => hq.le

end
end AggarwalHuang
