import AggarwalHuang.HalfExponentialQuarticPoleMoment

/-! # A uniform first moment of the half-speed quartic pole weight -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

private theorem half_exp_zero_fifth_moments :
    IntegrableOn (fun q : ℝ => Real.exp (-q/2)) (Ioi (0:ℝ)) volume ∧
    IntegrableOn (fun q : ℝ => Real.exp (-q/2)*q^5) (Ioi (0:ℝ)) volume ∧
    (∫ q in Ioi (0:ℝ),Real.exp (-q/2))=2 ∧
    (∫ q in Ioi (0:ℝ),Real.exp (-q/2)*q^5)=7680 := by
  let f₀ := fun q : ℝ => Real.exp (-q)
  let f₅ := fun q : ℝ => Real.exp (-q)*q^5
  have h₀ : IntegrableOn f₀ (Ioi (0:ℝ)) volume := integrableOn_exp_neg_Ioi 0
  have h₅ : IntegrableOn f₅ (Ioi (0:ℝ)) volume := integrable_positive_exp_nat_power 5
  have hComp₀ := (integrableOn_Ioi_comp_mul_left_iff f₀ 0 (a:=(1/2:ℝ)) (by norm_num)).mpr
    (by simpa only [mul_zero] using h₀)
  have hComp₅ := (integrableOn_Ioi_comp_mul_left_iff f₅ 0 (a:=(1/2:ℝ)) (by norm_num)).mpr
    (by simpa only [mul_zero] using h₅)
  have hEq₀ (q : ℝ) : f₀ ((1/2)*q)=Real.exp (-q/2) := by dsimp only [f₀];congr 1;ring
  have hEq₅ (q : ℝ) : Real.exp (-q/2)*q^5=32*f₅ ((1/2)*q) := by
    dsimp only [f₅]
    rw [show -((1/2:ℝ)*q)= -q/2 by ring]
    ring
  have hI₀ : IntegrableOn (fun q : ℝ => Real.exp (-q/2)) (Ioi (0:ℝ)) volume := by
    simpa only [hEq₀] using hComp₀
  have hI₅ : IntegrableOn (fun q : ℝ => Real.exp (-q/2)*q^5) (Ioi (0:ℝ)) volume := by
    simpa only [IntegrableOn, ← hEq₅] using hComp₅.const_mul 32
  have hInt₀ := integral_comp_mul_left_Ioi f₀ 0 (by norm_num : (0:ℝ)<1/2)
  have hInt₅ := integral_comp_mul_left_Ioi f₅ 0 (by norm_num : (0:ℝ)<1/2)
  simp only [mul_zero,smul_eq_mul,show ((1/2:ℝ)⁻¹)=2 by norm_num] at hInt₀ hInt₅
  have hBase₀ : (∫ q in Ioi (0:ℝ),f₀ q)=1 := by
    dsimp only [f₀]
    rw [integral_exp_neg_Ioi]
    simp
  have hBase₅ : (∫ q in Ioi (0:ℝ),f₅ q)=120 := by
    unfold f₅
    simpa [positiveExponentialMeasure, Nat.factorial] using integral_positive_exp_nat_power 5
  refine ⟨hI₀,hI₅,?_,?_⟩
  · simpa only [hEq₀,hBase₀,mul_one] using hInt₀
  · simp_rw [hEq₅]
    rw [integral_const_mul,hInt₅,hBase₅]
    norm_num

theorem halfQuartic_first_moment_integrable_integral_le :
    IntegrableOn (fun q : ℝ => halfExponentialQuarticPoleWeight q*q) (Ioi (0:ℝ)) volume ∧
      (∫ q in Ioi (0:ℝ),halfExponentialQuarticPoleWeight q*q) ≤ 250000 := by
  obtain ⟨hI₀,hI₅,hB₀,hB₅⟩ := half_exp_zero_fifth_moments
  let F := fun q : ℝ => halfExponentialQuarticPoleWeight q*q
  let M := fun q : ℝ => 32*(Real.exp (-q/2)+Real.exp (-q/2)*q^5)
  have hMI : IntegrableOn M (Ioi (0:ℝ)) volume := (hI₀.add hI₅).const_mul 32
  have hFM : Measurable F := by dsimp only [F,halfExponentialQuarticPoleWeight];fun_prop
  have hPoint (q : ℝ) (hq : 0 < q) : F q ≤ M q := by
    have hPoly : (1+q)^5 ≤ 32*(1+q^5) := by
      by_cases hqOne : q ≤ 1
      · have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+q) (by linarith only [hqOne] : 1+q ≤ 2) 5
        norm_num at hPow
        nlinarith only [hPow,pow_nonneg hq.le 5]
      · have hqBig : 1 ≤ q := (lt_of_not_ge hqOne).le
        have hPow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+q) (by linarith only [hqBig] : 1+q ≤ 2*q) 5
        nlinarith only [hPow]
    have hEq : F q=Real.exp (-q/2)*(1+q)^5 := by
      dsimp only [F,halfExponentialQuarticPoleWeight]
      field_simp [hq.ne']
      ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hPoly (Real.exp_nonneg _)).trans_eq (by dsimp only [M];ring)
  have hI : IntegrableOn F (Ioi (0:ℝ)) volume := hMI.mono' hFM.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => by
      rw [Real.norm_of_nonneg (mul_nonneg (halfExponentialQuarticPoleWeight_nonneg hq.le) hq.le)]
      exact hPoint q hq)
  have hComp := integral_mono_ae hI hMI ((ae_restrict_mem measurableSet_Ioi).mono hPoint)
  have hMIntegral : (∫ q in Ioi (0:ℝ),M q)=245824 := by
    dsimp only [M]
    rw [integral_const_mul,integral_add hI₀ hI₅,hB₀,hB₅]
    norm_num
  exact ⟨hI,hComp.trans (by rw [hMIntegral];norm_num)⟩

end
end AggarwalHuang
