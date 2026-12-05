module

public import HalfSpaceKPZ.Polymer.ReversibleChainFourthMoment

import Mathlib.Analysis.MeanInequalities

/-! # Eighth moments of discrete martingale increments -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem abs_pow_eighth (x : ℝ) : |x|^8 = x^8 := by
  rw [show (8:ℕ)=2*4 by decide,pow_mul,pow_mul,sq_abs]

theorem integrable_eighth_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 8 μ) : Integrable (fun x ↦ f x^8) μ :=
  (hf.integrable_norm_pow (by decide : (8:ℕ) ≠ 0)).congr (Eventually.of_forall fun x ↦ by
    change ‖f x‖^8 = f x^8
    rw [Real.norm_eq_abs,abs_pow_eighth])

private theorem abs_eighth_mixed_le (a b : ℝ) (k : ℕ) (hk : k ≤ 8) :
    |a^(8-k)*b^k| ≤ a^8+b^8 := by
  rw [abs_mul,abs_pow,abs_pow,← abs_pow_eighth a,← abs_pow_eighth b]
  by_cases h : |b| ≤ |a|
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg b) h k)
      (by positivity)).trans (by rw [← pow_add,Nat.sub_add_cancel hk]; exact le_add_of_nonneg_right (by positivity))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) (le_of_not_ge h) (8-k))
      (by positivity)).trans (by rw [← pow_add,Nat.sub_add_cancel hk]; exact le_add_of_nonneg_left (by positivity))

theorem integrable_eighth_mixed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} (ha : MemLp a 8 μ) (hb : MemLp b 8 μ) (k : ℕ) (hk : k ≤ 8) :
    Integrable (fun x ↦ a x^(8-k)*b x^k) μ :=
  ((integrable_eighth_of_memLp ha).add (integrable_eighth_of_memLp hb)).mono'
    ((ha.aestronglyMeasurable.pow _).mul (hb.aestronglyMeasurable.pow _))
    (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs,Pi.add_apply] using abs_eighth_mixed_le (a x) (b x) k hk)

private theorem eighth_remainder_monomial_le (a b : ℝ) (k : ℕ) (hk₀ : 2 ≤ k) (hk₁ : k ≤ 8) :
    a^(8-k)*b^k ≤ a^6*b^2+b^8 := by
  have h := le_abs_self (a^(8-k)*b^k)
  rw [abs_mul,abs_pow,abs_pow] at h
  refine h.trans ?_
  have he (x : ℝ) : |x|^6 = x^6 := by
    rw [show (6:ℕ)=2*3 by decide,pow_mul,pow_mul,sq_abs]
  rw [← he a,← sq_abs b,← abs_pow_eighth b]
  by_cases hba : |b| ≤ |a|
  · have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg b) hba (k-2))
      (a := |a|^(8-k)) (by positivity)
    have ht' := mul_le_mul_of_nonneg_right ht (sq_nonneg |b|)
    have he' : 8-k+(k-2) = 6 := by omega
    have hk' : k-2+2 = k := by omega
    calc
      _ = (|a|^(8-k)*|b|^(k-2))*|b|^2 := by rw [mul_assoc,← pow_add,hk']
      _ ≤ (|a|^(8-k)*|a|^(k-2))*|b|^2 := ht'
      _ ≤ _ := by rw [← pow_add,he']; exact le_add_of_nonneg_right (by positivity)
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) (le_of_not_ge hba) (8-k))
      (by positivity)).trans (by rw [← pow_add,Nat.sub_add_cancel hk₁]; exact le_add_of_nonneg_left (by positivity))

private theorem eighth_power_taylor_le (a b : ℝ) :
    (a+b)^8 ≤ a^8+8*(a^7*b)+256*(a^6*b^2+b^8) := by
  have h₂ := eighth_remainder_monomial_le a b 2 (by decide) (by decide)
  have h₃ := eighth_remainder_monomial_le a b 3 (by decide) (by decide)
  have h₄ := eighth_remainder_monomial_le a b 4 (by decide) (by decide)
  have h₅ := eighth_remainder_monomial_le a b 5 (by decide) (by decide)
  have h₆ := eighth_remainder_monomial_le a b 6 (by decide) (by decide)
  have h₇ := eighth_remainder_monomial_le a b 7 (by decide) (by decide)
  have h₈ := eighth_remainder_monomial_le a b 8 (by decide) (by decide)
  norm_num at h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have e : (a+b)^8 = a^8+8*(a^7*b)+28*(a^6*b^2)+56*(a^5*b^3)+70*(a^4*b^4)+
      56*(a^3*b^5)+28*(a^2*b^6)+8*(a*b^7)+b^8 := by ring
  rw [e]
  have hNon : 0 ≤ a^6*b^2+b^8 := by positivity
  linarith only [h₂,h₃,h₄,h₅,h₆,h₇,h₈,hNon]

private theorem eighth_mixed_holder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : Ω → ℝ} (ha : MemLp a 8 μ) (hb : MemLp b 8 μ) :
    (∫ x, a x^6*b x^2 ∂μ) ≤
      (∫ x, a x^8 ∂μ) ^ (3/4:ℝ) * (∫ x, b x^8 ∂μ) ^ (1/4:ℝ) := by
  have hC : Real.HolderConjugate (4/3:ℝ) 4 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have eqA (z : ℝ) : (z^6)^(4/3:ℝ) = z^8 := by
    rw [← show |z|^6 = z^6 by rw [show (6:ℕ)=2*3 by decide,pow_mul,pow_mul,sq_abs],
      ← Real.rpow_natCast_mul (abs_nonneg z)]
    norm_num [Real.rpow_natCast,abs_pow_eighth]
  have eqB (z : ℝ) : (z^2)^(4:ℝ) = z^8 := by
    rw [show (4:ℝ) = (4:ℕ) by norm_num,Real.rpow_natCast,← pow_mul]
  have hA : MemLp (fun x ↦ a x^6) (ENNReal.ofReal (4/3)) μ := by
    apply (integrable_norm_rpow_iff (ha.aestronglyMeasurable.pow 6) (by norm_num) (by simp)).mp
    refine (integrable_eighth_of_memLp ha).congr (Eventually.of_forall fun x ↦ ?_)
    change a x^8 = ‖a x^6‖ ^ (ENNReal.ofReal (4/3)).toReal
    rw [ENNReal.toReal_ofReal (by norm_num),Real.norm_of_nonneg (by positivity),eqA]
  have hB : MemLp (fun x ↦ b x^2) (ENNReal.ofReal 4) μ := by
    apply (integrable_norm_rpow_iff (hb.aestronglyMeasurable.pow 2) (by norm_num) (by simp)).mp
    refine (integrable_eighth_of_memLp hb).congr (Eventually.of_forall fun x ↦ ?_)
    change b x^8 = ‖b x^2‖ ^ (ENNReal.ofReal 4).toReal
    rw [ENNReal.toReal_ofReal (by norm_num),Real.norm_of_nonneg (by positivity),eqB]
  convert integral_mul_le_Lp_mul_Lq_of_nonneg hC (Eventually.of_forall fun x ↦ by positivity)
    (Eventually.of_forall fun x ↦ by positivity) hA hB using 1
  simp_rw [eqA,eqB,show (1:ℝ)/(4/3) = 3/4 by norm_num]

/-- The fourth root of the eighth moment obeys a linear martingale
increment recurrence. -/
theorem fourthRoot_eighthMoment_add_of_orthogonal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : Ω → ℝ} (ha : MemLp a 8 μ) (hb : MemLp b 8 μ)
    (hOrth : (∫ x, a x^7*b x ∂μ) = 0) :
    (∫ x, (a x+b x)^8 ∂μ)^(1/4:ℝ) ≤
      (∫ x, a x^8 ∂μ)^(1/4:ℝ)+64*(∫ x, b x^8 ∂μ)^(1/4:ℝ) := by
  let A := ∫ x, a x^8 ∂μ
  let B := ∫ x, b x^8 ∂μ
  let u := A^(1/4:ℝ)
  let v := B^(1/4:ℝ)
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hu : 0 ≤ u := Real.rpow_nonneg hA _
  have hv : 0 ≤ v := Real.rpow_nonneg hB _
  have hAu : A = u^4 := by
    unfold u
    rw [← Real.rpow_mul_natCast hA]
    norm_num
  have hBv : B = v^4 := by
    unfold v
    rw [← Real.rpow_mul_natCast hB]
    norm_num
  have hAp : A^(3/4:ℝ) = u^3 := by
    unfold u
    rw [← Real.rpow_mul_natCast hA]
    norm_num
  have hMix := eighth_mixed_holder μ ha hb
  change (∫ x, a x^6*b x^2 ∂μ) ≤ A^(3/4:ℝ)*v at hMix
  rw [hAp] at hMix
  have hiA := integrable_eighth_of_memLp ha
  have hiB := integrable_eighth_of_memLp hb
  have hiCross : Integrable (fun x ↦ a x^7*b x) μ := by
    simpa using integrable_eighth_mixed ha hb 1 (by decide)
  have hiMix : Integrable (fun x ↦ a x^6*b x^2) μ := integrable_eighth_mixed ha hb 2 (by decide)
  have hI : (∫ x, (a x+b x)^8 ∂μ) ≤ A+256*((∫ x, a x^6*b x^2 ∂μ)+B) := by
    let C (x : Ω) := 8*(a x^7*b x)
    let M (x : Ω) := a x^6*b x^2+b x^8
    let G (x : Ω) := a x^8+C x
    have hC : Integrable C μ := hiCross.const_mul 8
    have hM : Integrable M μ := hiMix.add hiB
    have hG : Integrable G μ := hiA.add hC
    calc
      _ ≤ ∫ x, G x+256*M x ∂μ := integral_mono_of_nonneg
        (Eventually.of_forall fun x ↦ by positivity) (hG.add (hM.const_mul _))
        (Eventually.of_forall fun x ↦ eighth_power_taylor_le (a x) (b x))
      _ = _ := by
        rw [integral_add hG (hM.const_mul _),integral_const_mul,integral_add hiA hC,
          integral_add hiMix hiB]
        simp only [C,integral_const_mul,hOrth,mul_zero,add_zero,A,B]
  have hPower : (∫ x, (a x+b x)^8 ∂μ) ≤ (u+64*v)^4 := by
    refine hI.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hMix le_rfl)
      (by norm_num))).trans ?_)
    rw [hAu,hBv]
    have he : (u+64*v)^4 - (u^4+256*(u^3*v+v^4)) =
        24576*u^2*v^2+1048576*u*v^3+16776960*v^4 := by ring
    have hNon : 0 ≤ 24576*u^2*v^2+1048576*u*v^3+16776960*v^4 := by positivity
    linarith only [he,hNon]
  have hbound := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hPower
    (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ u+64*v)] at hbound
  norm_num at hbound
  exact hbound

end HalfSpaceKPZ.Polymer
