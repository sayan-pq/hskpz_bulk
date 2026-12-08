import SixVertexJams.GeometricContourCoefficient

/-! # The positive Cauchy contour equals the geometric wave coefficient sum -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory
open scoped ENNReal

noncomputable section

private theorem continuous_pngCircularWave_comp {a r : ℝ} (ha : 0 < a)
    (hr : a*Real.exp r < 1) (p q : ℕ) (x : ℤ) : Continuous (fun t =>
      pngCircularWave a p q x (pngContourCircle r t)) := by
  unfold pngCircularWave
  have hZ := continuous_pngContourCircle r
  have hz (t : ℝ) : pngContourCircle r t ≠ 0 := pngContourCircle_ne_zero _ _
  have hd (t : ℝ) : 1-(a : ℂ)*pngContourCircle r t ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, norm_pngContourCircle] at he
    linarith
  exact (continuous_const.mul (hZ.zpow₀ _ fun t => Or.inl (hz t))).mul
    (((continuous_const.sub (continuous_const.div hZ hz)).pow _).div
      ((continuous_const.sub (continuous_const.mul hZ)).pow _) (fun t => pow_ne_zero _ (hd t)))

private theorem pngCircularWave_add_nat (a : ℝ) (p q : ℕ) (x : ℤ) (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    pngCircularWave a p q (x+(k : ℤ)) z =
      pngCircularWave a p q x z * z^(-(k : ℤ)) := by
  unfold pngCircularWave
  rw [neg_add, zpow_add₀ hz]
  ring

set_option maxHeartbeats 1700000 in
/-- Expanding the Cauchy factor and extracting the two angular
coefficients gives the geometric positive kernel used by the finite model. -/
theorem pngUnscaledPositiveKernel_eq_wave_sum {a r s : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hr : a*Real.exp r < 1) (hr' : a*Real.exp (-r) < 1)
    (hs : a*Real.exp s < 1) (hs' : a*Real.exp (-s) < 1) (hrs : 0 < r+s)
    (p q : ℕ) (x : ℤ) (p' q' : ℕ) (y : ℤ) :
    pngUnscaledPositiveKernel a p q x p' q' y r s =
      (1-a)^((q:ℤ)-p+p'-q') *
        ∑' k : ℕ, pngWaveCoefficient a p q (x+(k : ℤ)) * pngWaveCoefficient a q' p' (y+(k : ℤ)) := by
  let A := pngAngularInterval
  let μ := (volume : Measure ℝ).restrict A
  let ν := μ.prod μ
  let Z := pngContourCircle r
  let W := pngContourCircle s
  let T (z : ℝ × ℝ) := (Z z.1*W z.2)⁻¹
  let R := Real.exp (-(r+s))
  have hR : R < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hrs)
  have hR₀ : 0 ≤ R := Real.exp_nonneg _
  have hTR (z : ℝ × ℝ) : ‖T z‖ = R := by
    unfold T R Z W
    rw [norm_inv, norm_mul, norm_pngContourCircle, norm_pngContourCircle, ← Real.exp_add, Real.exp_neg]
  let F (k : ℕ) (z : ℝ × ℝ) := pngCircularWave a p q (x+(k : ℤ)) (Z z.1) *
    pngCircularWave a q' p' (y+(k : ℤ)) (W z.2)
  have hProd (k : ℕ) (z : ℝ × ℝ) :
      F k z = pngCircularWave a p q x (Z z.1) * pngCircularWave a q' p' y (W z.2) * T z ^ k := by
    unfold F T
    rw [pngCircularWave_add_nat _ _ _ _ _ (pngContourCircle_ne_zero r z.1),
      pngCircularWave_add_nat _ _ _ _ _ (pngContourCircle_ne_zero s z.2),
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_inv_rev, mul_pow, inv_pow, inv_pow]
    ring
  have he (z : ℝ × ℝ) :
      pngCircularWave a p q x (Z z.1) * pngCircularWave a q' p' y (W z.2) / (1-T z) =
        ∑' k, F k z := by
    simp_rw [hProd]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by rwa [hTR]), div_eq_mul_inv]
  have hM (k : ℕ) : Continuous (F k) :=
    ((continuous_pngCircularWave_comp ha hr p q _).comp continuous_fst).mul
      ((continuous_pngCircularWave_comp ha hs q' p' _).comp continuous_snd)
  have hUi : IsCompact (A ×ˢ A) := isCompact_Icc.prod isCompact_Icc
  have hν : ν = (volume : Measure (ℝ × ℝ)).restrict (A ×ˢ A) := Measure.prod_restrict _ _
  have hint (k : ℕ) : Integrable (F k) ν := by
    rw [hν]
    exact (hM k).continuousOn.integrableOn_compact hUi
  obtain ⟨M₀,hM₀⟩ := hUi.bddAbove_image (show ContinuousOn (fun z : ℝ × ℝ =>
      ‖pngCircularWave a p q x (Z z.1) * pngCircularWave a q' p' y (W z.2)‖) (A ×ˢ A) from
    (((continuous_pngCircularWave_comp ha hr p q x).comp continuous_fst).mul
      ((continuous_pngCircularWave_comp ha hs q' p' y).comp continuous_snd)).norm.continuousOn)
  let M := max M₀ 0
  have hMnon : 0 ≤ M := le_max_right _ _
  have hBd (k : ℕ) : ∀ᵐ z ∂ν, ‖F k z‖ ≤ M*R^k := by
    rw [hν]
    filter_upwards [ae_restrict_mem ((measurableSet_Icc : MeasurableSet A).prod measurableSet_Icc)]
      with z hz
    rw [hProd,norm_mul,norm_pow,hTR]
    exact mul_le_mul_of_nonneg_right ((hM₀ (Set.mem_image_of_mem _ hz)).trans (le_max_left _ _)) (pow_nonneg hR₀ _)
  have hn (k : ℕ) : (∫ z, ‖F k z‖ ∂ν) ≤ ν.real univ*M*R^k := by
    have hC : Integrable (fun _ : ℝ × ℝ => M*R^k) ν := by
      rw [hν]
      exact integrableOn_const hUi.measure_lt_top.ne
    have h := integral_mono_ae (hint k).norm hC (hBd k)
    rw [integral_const, smul_eq_mul, ← mul_assoc] at h
    exact h
  have hsum : Summable (fun k => ∫ z, ‖F k z‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hn
      ((summable_geometric_of_lt_one hR₀ hR).mul_left (ν.real univ*M))
  have hAbs : Summable (fun k => ∫ z, F k z ∂ν) :=
    (Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => norm_integral_le_integral_norm _) hsum).of_norm
  have hInt (k : ℕ) : (∫ z, F k z ∂ν).re =
      (2*Real.pi)^2 * ((1-a)^((q:ℤ)-p+p'-q') *
        (pngWaveCoefficient a p q (x+(k : ℤ)) * pngWaveCoefficient a q' p' (y+(k : ℤ)))) := by
    have hA := integral_pngCircularWave ha ha' hr hr' p q (x+(k : ℤ))
    have hB := integral_pngCircularWave ha ha' hs hs' q' p' (y+(k : ℤ))
    have hProd' := integral_prod_mul (μ := (volume : Measure ℝ).restrict pngAngularInterval)
      (ν := (volume : Measure ℝ).restrict pngAngularInterval)
      (fun t => pngCircularWave a p q (x+(k : ℤ)) (pngContourCircle r t))
      (fun t => pngCircularWave a q' p' (y+(k : ℤ)) (pngContourCircle s t))
    change (∫ z, F k z ∂ν) = _ at hProd'
    rw [hProd', hA, hB]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [show (q : ℤ)-p+p'-q' = ((q : ℤ)-p)+((p' : ℤ)-q') by ring,
      zpow_add₀ (sub_pos.mpr ha').ne']
    ring
  unfold pngUnscaledPositiveKernel pngUnscaledPositiveIntegrand
  have hmeas : MeasurableSet pngAngularInterval := measurableSet_Icc
  rw [integral_indicator (hmeas.prod hmeas)]
  change (∫ z, pngCircularWave a p q x (Z z.1)*pngCircularWave a q' p' y (W z.2)/(1-T z)
    ∂((volume : Measure (ℝ × ℝ)).restrict (A ×ˢ A))).re / (2*Real.pi)^2 = _
  rw [← hν]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hint hsum, Complex.re_tsum hAbs]
  simp_rw [hInt, tsum_mul_left]
  field_simp [Real.pi_ne_zero]

end

end SixVertexJams.GeometricLPP
