import SixVertexJams.GeometricAnalyticSeries
import SixVertexJams.GeometricPNGContourRescale

/-! # Extraction of one geometric PNG Laurent coefficient -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory SixVertexJams.SchurProcess
open scoped Interval Topology

noncomputable section

def pngContourCircle (r t : ℝ) : ℂ :=
  Complex.exp (pngVerticalCoordinate r t)

theorem norm_pngContourCircle (r t : ℝ) : ‖pngContourCircle r t‖ = Real.exp r := by
  rw [pngContourCircle, Complex.norm_exp]
  simp [pngVerticalCoordinate, Complex.mul_re]

theorem pngContourCircle_ne_zero (r t : ℝ) : pngContourCircle r t ≠ 0 :=
  Complex.exp_ne_zero _

theorem continuous_pngContourCircle (r : ℝ) : Continuous (pngContourCircle r) := by
  unfold pngContourCircle pngVerticalCoordinate
  fun_prop

theorem integral_pngContourCircle_zpow (r : ℝ) (k : ℤ) :
    (∫ t in pngAngularInterval, pngContourCircle r t ^ k) = if k=0 then (2*Real.pi : ℝ) else 0 := by
  rw [pngAngularInterval, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hk : k=0
  · subst k
    simp [two_mul]
  · rw [if_neg hk]
    have hC (t : ℝ) : pngContourCircle r t ^ k =
        Complex.exp ((k : ℂ)*(r : ℂ))*Complex.exp (((k : ℂ)*Complex.I)*(t : ℂ)) := by
      unfold pngContourCircle pngVerticalCoordinate
      rw [← Complex.exp_int_mul, mul_add, Complex.exp_add]
      congr 1
      ring
    simp_rw [hC]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex
      (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
    have hP : Complex.exp (((k : ℂ)*Complex.I)*(Real.pi : ℂ)) =
        Complex.exp (((k : ℂ)*Complex.I)*((-Real.pi : ℝ) : ℂ)) := by
      rw [mul_assoc, mul_assoc, Complex.exp_int_mul, Complex.exp_int_mul]
      rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, Complex.ofReal_neg,
        mul_neg, Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      norm_num
    rw [hP, sub_self, zero_div, mul_zero]
    simp

/-- The unnormalized Laurent coefficient of one geometric PNG contour
factor at the chosen height. -/
def pngWaveCoefficient (a : ℝ) (p q : ℕ) (x : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (p+1), geometricInverseCoeff a p j *
    (if 0 ≤ x+(j : ℤ) then geometricTransferCoeff a q (x+(j : ℤ)).toNat else 0)

private theorem integral_geometricTransfer_mul_circle_zpow {a r : ℝ} (ha : 0 < a)
    (hp : a*Real.exp r < 1) (q : ℕ) (x : ℤ) :
    (∫ t in pngAngularInterval,
      pngContourCircle r t ^ (-x) * (((1-(a : ℂ)*pngContourCircle r t)⁻¹)^q)) =
      (2*Real.pi : ℝ) * (if 0 ≤ x then geometricTransferCoeff a q x.toNat else 0 : ℝ) := by
  let μ := (volume : Measure ℝ).restrict pngAngularInterval
  let f (k : ℕ) (t : ℝ) :=
    (geometricTransferCoeff a q k : ℂ) * pngContourCircle r t ^ ((k : ℤ)-x)
  have hFn (k : ℕ) (t : ℝ) : ‖f k t‖ =
      geometricTransferCoeff a q k * Real.exp r ^ (-x) * Real.exp r ^ k := by
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (geometricTransferCoeff_nonneg ha.le _ _),
      norm_zpow, norm_pngContourCircle]
    rw [sub_eq_add_neg, zpow_add₀ (Real.exp_pos r).ne', zpow_natCast]
    ring
  have hμ : μ univ ≠ ⊤ := by
    unfold μ pngAngularInterval
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμ⟩
  have hf (k : ℕ) : Integrable (f k) μ := by
    refine (integrable_const (μ := μ) (geometricTransferCoeff a q k * Real.exp r ^ (-x) * Real.exp r ^ k)).mono'
      ?_ (ae_of_all _ fun t => le_of_eq (hFn k t))
    exact continuous_const.aestronglyMeasurable.mul
      (((continuous_pngContourCircle r).zpow₀ _ (fun t => Or.inl (pngContourCircle_ne_zero r t))).aestronglyMeasurable)
  have hsum : Summable (fun k => ∫ t, ‖f k t‖ ∂μ) := by
    have hS := summable_norm_geometricTransferCoeff_mul_pow ha.le ((Real.exp r : ℝ) : ℂ)
      (by simpa only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le] using hp) q
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le,
      Real.norm_of_nonneg (geometricTransferCoeff_nonneg ha.le q _)] at hS
    simp_rw [hFn, integral_const, smul_eq_mul]
    convert (hS.mul_left ((μ.real univ) * Real.exp r ^ (-x))) using 1
    funext k
    ring
  have hE (t : ℝ) : pngContourCircle r t ^ (-x) * (((1-(a : ℂ)*pngContourCircle r t)⁻¹)^q) =
      ∑' k, f k t := by
    have hN : a*‖pngContourCircle r t‖ < 1 := by rwa [norm_pngContourCircle]
    have h := (geometricTransferCoeff_hasSum_mul_pow ha.le (pngContourCircle r t) hN q).tsum_eq
    rw [← h, ← tsum_mul_left]
    congr 1
    funext k
    unfold f
    rw [sub_eq_add_neg, zpow_add₀ (pngContourCircle_ne_zero r t), zpow_natCast]
    ring
  simp_rw [hE]
  rw [← integral_tsum_of_summable_integral_norm hf hsum]
  have hInt (k : ℕ) : (∫ t, f k t ∂μ) =
      (geometricTransferCoeff a q k : ℂ) * (if (k : ℤ)=x then (2*Real.pi : ℂ) else 0) := by
    unfold f μ
    rw [integral_const_mul, integral_pngContourCircle_zpow r]
    simp only [sub_eq_zero]
    split_ifs <;> push_cast <;> simp
  simp_rw [hInt]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, tsum_eq_single x.toNat]
    · simp [Int.toNat_of_nonneg hx, mul_comm]
    · intro k hk
      have hp : (k : ℤ) ≠ x := by
        intro h
        apply hk
        simp [← h]
      simp [hp]
  · rw [if_neg hx, Complex.ofReal_zero, mul_zero]
    have hZ (k : ℕ) : (geometricTransferCoeff a q k : ℂ) *
        (if (k : ℤ)=x then (2*Real.pi : ℂ) else 0) = 0 := by
      have hp : (k : ℤ) ≠ x := by intro h; exact hx (h ▸ Int.natCast_nonneg k)
      simp [hp]
    simp_rw [hZ]
    simp

/-- Every admissible radius extracts the same Laurent coefficient of the
normalized geometric contour wave. -/
theorem integral_pngCircularWave {a r : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hp : a*Real.exp r < 1) (hm : a*Real.exp (-r) < 1)
    (p q : ℕ) (x : ℤ) :
    (∫ t in pngAngularInterval, pngCircularWave a p q x (pngContourCircle r t)) =
      ((1-(a : ℂ))^((q : ℤ)-p)) * (2*Real.pi : ℝ) * (pngWaveCoefficient a p q x : ℝ) := by
  let Z := pngContourCircle r
  let D := (1-(a : ℂ))^((q : ℤ)-p)
  let F (j : ℕ) (t : ℝ) := (geometricInverseCoeff a p j : ℂ)*Z t ^ (-(x+(j : ℤ))) *
    (((1-(a : ℂ)*Z t)⁻¹)^q)
  have hF (t : ℝ) : pngCircularWave a p q x (Z t) = D * ∑ j ∈ Finset.range (p+1), F j t := by
    have h := eval_geometricInversePolynomial_complex a p (Z t)⁻¹
    unfold pngCircularWave F D
    rw [div_eq_mul_inv (a : ℂ) (Z t), ← h, div_eq_mul_inv, ← inv_pow]
    rw [mul_assoc ((1-(a : ℂ))^((q : ℤ)-p))]
    apply congrArg (fun s : ℂ => _*s)
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hz : Z t ≠ 0 := pngContourCircle_ne_zero r t
    rw [neg_add, zpow_add₀ hz, zpow_neg, zpow_neg, zpow_natCast, inv_pow]
    ring
  change (∫ t in pngAngularInterval, pngCircularWave a p q x (Z t)) = _
  simp_rw [hF]
  rw [integral_const_mul, integral_finset_sum]
  · have hI (j : ℕ) :
        (∫ t in pngAngularInterval, F j t) = (geometricInverseCoeff a p j : ℂ) *
          ((2*Real.pi : ℝ) * (if 0 ≤ x+(j : ℤ) then geometricTransferCoeff a q (x+(j : ℤ)).toNat else 0 : ℝ)) := by
      unfold F
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      exact congrArg (_*·) (integral_geometricTransfer_mul_circle_zpow ha hp q _)
    simp_rw [hI]
    unfold pngWaveCoefficient
    push_cast
    unfold D
    rw [mul_assoc]
    apply congrArg (fun s : ℂ => _ * s)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro j hj
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    unfold F
    have hZ (t : ℝ) : Z t ≠ 0 := pngContourCircle_ne_zero _ _
    have hDen (t : ℝ) : 1-(a : ℂ)*Z t ≠ 0 := by
      intro h
      have he := congrArg norm (sub_eq_zero.mp h)
      rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,norm_pngContourCircle] at he
      linarith
    have hz : Continuous Z := continuous_pngContourCircle _
    exact (continuous_const.mul (hz.zpow₀ _ (fun t => Or.inl (hZ t)))).mul
      (((continuous_const.sub (continuous_const.mul hz)).inv₀ hDen).pow _)

end

end SixVertexJams.GeometricLPP
