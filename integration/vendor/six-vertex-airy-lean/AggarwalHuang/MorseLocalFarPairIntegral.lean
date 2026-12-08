import AggarwalHuang.FourPoleNearFarBoxIntegral
import AggarwalHuang.DysonNearFarLogarithmicBudget

/-!
# A fixed local Morse disk paired with an exterior phase interval

The local radius cancels against the genuine local integration length.
The pointwise punctured-half-plane and phase-ratio estimates give a
fourth-power logarithmic integral bound.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

def localFarPhaseWeightedPair (f V Z W : ℝ → ℂ) (β : ℝ → ℝ) (p : ℝ×ℝ) : ℝ :=
  Real.exp (-β p.1-p.2)*(‖V p.1‖*‖W p.2‖/‖f p.1-Z p.2‖^2)

theorem localFarPhaseWeightedPair_nonneg (f V Z W : ℝ → ℂ) (β : ℝ → ℝ) (p : ℝ×ℝ) :
    0 ≤ localFarPhaseWeightedPair f V Z W β p := by
  unfold localFarPhaseWeightedPair
  positivity

theorem localFarPhaseWeightedPair_le_quartic_envelope
    {P r p q : ℝ} (hP : 2 ≤ P) (hr : 0 < r)
    (f V Z W : ℝ → ℂ) (β : ℝ → ℝ)
    (hq : 0 < q) (hβ : 0 ≤ β p) (hβUpper : β p ≤ 100*(P^2)⁻¹)
    (hPair : r*‖V p‖*‖W q‖/‖f p-Z q‖^2 ≤
      16*(1+q⁻¹)*(1+(Real.log (‖f p-star (Z q)‖/‖f p-Z q‖))^2))
    (hLog : |Real.log (‖f p-star (Z q)‖/‖f p-Z q‖)| ≤
      2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(β p+q)) :
    localFarPhaseWeightedPair f V Z W β (p,q) ≤
      (16*(dysonNearFarLogConstant P)^2/r)*exponentialQuarticPoleWeight q := by
  let C := dysonNearFarLogConstant P
  let L := Real.log (‖f p-star (Z q)‖/‖f p-Z q‖)
  have hC : 11 ≤ C := (dysonNearFarLogConstant_bounds hP).1
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hεOne : (P^2)⁻¹ ≤ 1 := (inv_le_one₀ (sq_pos_of_pos hP0)).mpr (by nlinarith only [hP])
  have hBeta100 : β p ≤ 100 := hβUpper.trans (by linarith only [hεOne])
  have hLogLinear : 1+|L| ≤ C+11*q := by
    change |L| ≤ _ at hLog
    dsimp only [C,dysonNearFarLogConstant]
    linarith only [hLog,hBeta100]
  have hLogFactor : 1+|L| ≤ C*(1+q) := by
    have h := mul_le_mul_of_nonneg_right hC hq.le
    nlinarith only [hLogLinear,h]
  have hSq : 1+L^2 ≤ C^2*(1+q)^4 := by
    have hFirst : 1+L^2 ≤ (1+|L|)^2 := by
      have hAbs : |L|^2=L^2 := sq_abs L
      nlinarith only [hAbs,abs_nonneg L]
    have hSecond := (sq_le_sq₀ (by positivity : 0 ≤ 1+|L|)
      (mul_nonneg hC0 (by linarith only [hq] : 0 ≤ 1+q))).mpr hLogFactor
    have hPower : (1+q)^2 ≤ (1+q)^4 := by
      have h := mul_nonneg (mul_nonneg hq.le (by linarith only [hq] : 0 ≤ 2+q)) (sq_nonneg (1+q))
      nlinarith only [h]
    have hThird := mul_le_mul_of_nonneg_left hPower (sq_nonneg C)
    nlinarith only [hFirst,hSecond,hThird]
  have hInvWeight : 0 ≤ 1+q⁻¹ := by positivity
  have hExp : Real.exp (-β p-q) ≤ Real.exp (-q) := Real.exp_le_exp.mpr (by linarith only [hβ])
  have hScaled : r*localFarPhaseWeightedPair f V Z W β (p,q) ≤
      16*C^2*exponentialQuarticPoleWeight q := by
    calc
      _ = Real.exp (-β p-q)*(r*‖V p‖*‖W q‖/‖f p-Z q‖^2) := by
        unfold localFarPhaseWeightedPair
        ring
      _ ≤ Real.exp (-β p-q)*(16*(1+q⁻¹)*(1+L^2)) :=
        mul_le_mul_of_nonneg_left hPair (Real.exp_nonneg _)
      _ ≤ Real.exp (-q)*(16*(1+q⁻¹)*(C^2*(1+q)^4)) :=
        mul_le_mul hExp (mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 16*(1+q⁻¹)))
          (by positivity : 0 ≤ 16*(1+q⁻¹)*(1+L^2)) (Real.exp_nonneg _)
      _ = _ := by unfold exponentialQuarticPoleWeight;ring
  have h : localFarPhaseWeightedPair f V Z W β (p,q) ≤
      (16*C^2*exponentialQuarticPoleWeight q)/r :=
    (le_div_iff₀ hr).mpr (by nlinarith only [hScaled])
  convert h using 1
  ring

theorem localFarPhaseWeightedPair_integral_le_log_four_of_geometry
    {P r : ℝ} (hP : 2 ≤ P) (hr : 0 < r)
    (f V Z W : ℝ → ℂ) (β : ℝ → ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    let ν := (volume : Measure ℝ).restrict (Ioi (100*(P^2)⁻¹))
    AEStronglyMeasurable (localFarPhaseWeightedPair f V Z W β) (μ.prod ν) →
    (∀ p ∈ Icc (-(10*r)) (10*r),0 ≤ β p ∧ β p ≤ 100*(P^2)⁻¹) →
    (∀ p ∈ Icc (-(10*r)) (10*r),∀ q ∈ Ioi (100*(P^2)⁻¹),
      r*‖V p‖*‖W q‖/‖f p-Z q‖^2 ≤
        16*(1+q⁻¹)*(1+(Real.log (‖f p-star (Z q)‖/‖f p-Z q‖))^2)) →
    (∀ p ∈ Icc (-(10*r)) (10*r),∀ q ∈ Ioi (100*(P^2)⁻¹),
      |Real.log (‖f p-star (Z q)‖/‖f p-Z q‖)| ≤
        2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1000+11*(β p+q)) →
    Integrable (localFarPhaseWeightedPair f V Z W β) (μ.prod ν) ∧
      (∫ p,localFarPhaseWeightedPair f V Z W β p ∂μ.prod ν) ≤
        100000000000000*(Real.log P)^4 := by
  intro μ ν hMeas hBeta hPair hLog
  let C := dysonNearFarLogConstant P
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε100 : 0 < 100*(P^2)⁻¹ := by positivity
  have hCut : (P^2)⁻¹ ≤ 100*(P^2)⁻¹ := by linarith only [hε]
  have hGFull := integrableOn_exponentialQuarticPoleWeight hε
  have hG : Integrable exponentialQuarticPoleWeight ν :=
    hGFull.mono_set (fun q hq => lt_of_le_of_lt hCut hq)
  have hGUpper : (∫ q,exponentialQuarticPoleWeight q ∂ν) ≤ 182*Real.log P := by
    have hNonneg : ∀ᵐ q ∂volume.restrict (Ioi ((P^2)⁻¹)),0 ≤ exponentialQuarticPoleWeight q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact exponentialQuarticPoleWeight_nonneg (hε.trans hq).le
    have h := setIntegral_mono_set hGFull hNonneg
      (Filter.Eventually.of_forall fun q (hq : q ∈ Ioi (100*(P^2)⁻¹)) =>
        lt_of_le_of_lt (by linarith only [hε] : (P^2)⁻¹ ≤ 100*(P^2)⁻¹) (mem_Ioi.mp hq))
    exact h.trans (integral_exponentialQuarticPoleWeight_le_log hP)
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have hEnv : Integrable (fun p : ℝ×ℝ => (16*C^2/r)*exponentialQuarticPoleWeight p.2) (μ.prod ν) := by
    have h := (hOne.mul_prod hG).const_mul (16*C^2/r)
    simpa only [one_mul] using h
  have hDomain : ∀ᵐ p ∂μ.prod ν,p.1 ∈ Icc (-(10*r)) (10*r) ∧ p.2 ∈ Ioi (100*(P^2)⁻¹) := by
    have hA : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p.1 ∈ Icc (-(10*r)) (10*r) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc : ∀ᵐ p ∂μ,p ∈ Icc (-(10*r)) (10*r))
    have hB : ∀ᵐ p : ℝ×ℝ ∂μ.prod ν,p.2 ∈ Ioi (100*(P^2)⁻¹) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi : ∀ᵐ q ∂ν,q ∈ Ioi (100*(P^2)⁻¹))
    exact hA.and hB
  have hDom : ∀ᵐ p ∂μ.prod ν,localFarPhaseWeightedPair f V Z W β p ≤
      (16*C^2/r)*exponentialQuarticPoleWeight p.2 := by
    filter_upwards [hDomain] with p hp
    exact localFarPhaseWeightedPair_le_quartic_envelope hP hr f V Z W β (hε100.trans hp.2)
      (hBeta p.1 hp.1).1 (hBeta p.1 hp.1).2 (hPair p.1 hp.1 p.2 hp.2) (hLog p.1 hp.1 p.2 hp.2)
  have hI : Integrable (localFarPhaseWeightedPair f V Z W β) (μ.prod ν) :=
    hEnv.mono' hMeas (hDom.mono fun p hp => by
      rwa [Real.norm_of_nonneg (localFarPhaseWeightedPair_nonneg f V Z W β p)])
  have hIntegral := integral_mono_ae hI hEnv hDom
  have hMeasure : (∫ _ : ℝ,(1:ℝ) ∂μ)=20*r := by
    rw [integral_const]
    simp only [μ,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
      Real.volume_real_Icc_of_le (by linarith only [hr] : -(10*r) ≤ 10*r)]
    ring
  have hEnvEq : (∫ p : ℝ×ℝ,(16*C^2/r)*exponentialQuarticPoleWeight p.2 ∂μ.prod ν)=
      320*C^2*(∫ q,exponentialQuarticPoleWeight q ∂ν) := by
    have h := integral_prod_mul (μ := μ) (ν := ν) (fun _ : ℝ => (1:ℝ)) exponentialQuarticPoleWeight
    simp only [one_mul,hMeasure] at h
    rw [integral_const_mul,h]
    field_simp [hr.ne']
    ring
  rw [hEnvEq] at hIntegral
  refine ⟨hI,(hIntegral.trans (mul_le_mul_of_nonneg_left hGUpper (by positivity : 0 ≤ 320*C^2))).trans ?_⟩
  have hL := dyson_log_two_le_log_count hP
  have hL0 : 0 ≤ Real.log P := by linarith only [hL]
  obtain ⟨hC,hCB⟩ := dysonNearFarLogConstant_bounds hP
  have hSq := (sq_le_sq₀ (by linarith only [hC] : 0 ≤ dysonNearFarLogConstant P)
    (by positivity : 0 ≤ 10000*Real.log P)).mpr hCB
  have hScaled := mul_le_mul_of_nonneg_right hSq (by positivity : 0 ≤ 320*182*Real.log P)
  have hLift := mul_le_mul_of_nonneg_right hL (pow_nonneg hL0 3)
  dsimp only [C]
  nlinarith only [hScaled,hLift,pow_nonneg hL0 4]

end
end AggarwalHuang
