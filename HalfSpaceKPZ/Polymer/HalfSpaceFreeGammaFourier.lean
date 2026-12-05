module

public import HalfSpaceKPZ.Polymer.LogGammaDensity
import HalfSpaceKPZ.Polymer.WhittakerComplexBumpStade
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Characteristic functions of the free alternating log-gamma walk -/

noncomputable section

public section

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped ComplexConjugate ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The positive-oriented increment is the logarithm of a unit-scale
inverse-gamma variable. Reversing the orientation negates this law. -/
@[expose] def freeLogGammaStep (a : ℝ) : Measure ℝ := (inverseGammaMeasure a).map Real.log

/-- The increment over one whole alternation. The pair has zero drift and
its law is independent of which orientation comes first. -/
@[expose] def freeLogGammaPair (a : ℝ) : Measure ℝ :=
  freeLogGammaStep a ∗ (freeLogGammaStep a).map Neg.neg

/-- The real characteristic function of a paired increment. -/
@[expose] def freeLogGammaPairCF (a u : ℝ) : ℝ :=
  (‖Complex.Gamma ((a:ℂ)+(u:ℂ)*I)‖/Real.Gamma a)^2

theorem freeLogGammaStep_isProbabilityMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (freeLogGammaStep a) := by
  let _ := isProbabilityMeasure_inverseGammaMeasure ha
  exact (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance

private theorem freeLogGammaStep_eq_withDensity (a : ℝ) :
    freeLogGammaStep a = volume.withDensity (logInverseGammaDensity a 1) := by
  convert map_log_scale_inverseGammaMeasure (a := a) (c := 1) one_pos using 2
  simp [freeLogGammaStep]

/-- The free one-step Fourier transform is a vertical gamma quotient. -/
theorem charFun_freeLogGammaStep {a : ℝ} (ha : 0 < a) (u : ℝ) :
    charFun (freeLogGammaStep a) u =
      Complex.Gamma ((a:ℂ)-(u:ℂ)*I)/(Real.Gamma a:ℂ) := by
  let z := (a:ℂ)-(u:ℂ)*I
  have hz : 0 < z.re := by simpa [z] using ha
  have hp (x : ℝ) : 0 ≤ 1/Real.Gamma a*Real.exp (-a*x-Real.exp (-x)) :=
    mul_nonneg (div_nonneg zero_le_one (Real.Gamma_pos_of_pos ha).le) (Real.exp_nonneg _)
  rw [charFun_apply_real,freeLogGammaStep_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (measurable_logInverseGammaDensity _ _)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [show Complex.Gamma ((a:ℂ)-(u:ℂ)*I)/(Real.Gamma a:ℂ) =
      (1/(Real.Gamma a:ℂ)) * Complex.Gamma z by dsimp [z]; ring,
    ← integral_complexLogInverseGammaWeight hz,← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [logInverseGammaDensity,Real.one_rpow,one_mul,ENNReal.toReal_ofReal (hp x),
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one]
  rw [mul_assoc,Complex.ofReal_exp,← Complex.exp_add]
  congr 2
  dsimp [complexLogInverseGammaWeight,z]
  push_cast
  ring

/-- The actual law of the difference of the two independent log increments
has the nonnegative real characteristic function given by the squared norm. -/
theorem charFun_freeLogGammaPair {a : ℝ} (ha : 0 < a) (u : ℝ) :
    charFun (freeLogGammaPair a) u = (freeLogGammaPairCF a u : ℂ) := by
  let _ := freeLogGammaStep_isProbabilityMeasure ha
  let _ : IsProbabilityMeasure ((freeLogGammaStep a).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  have hneg : (fun x : ℝ => -x) = ((-1:ℝ) * ·) := by funext x; ring
  rw [freeLogGammaPair,charFun_conv,show (Neg.neg : ℝ → ℝ) = _ from hneg,
    charFun_map_mul,neg_one_mul,charFun_neg,charFun_freeLogGammaStep ha,Complex.mul_conj']
  rw [freeLogGammaPairCF,Complex.ofReal_pow,norm_div,
    Complex.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le]
  have he : (a:ℂ)-(u:ℂ)*I = conj ((a:ℂ)+(u:ℂ)*I) := by simp; ring
  rw [he,Complex.Gamma_conj,RCLike.norm_conj]

theorem freeLogGammaPairCF_nonneg (a u : ℝ) : 0 ≤ freeLogGammaPairCF a u := sq_nonneg _

theorem freeLogGammaPairCF_le_one {a : ℝ} (ha : 0 < a) (u : ℝ) : freeLogGammaPairCF a u ≤ 1 := by
  let _ := freeLogGammaStep_isProbabilityMeasure ha
  have h := norm_charFun_le_one (μ := freeLogGammaStep a) u
  rw [charFun_freeLogGammaStep ha,norm_div,Complex.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le] at h
  have he : (a:ℂ)-(u:ℂ)*I = conj ((a:ℂ)+(u:ℂ)*I) := by simp; ring
  rw [he,Complex.Gamma_conj,RCLike.norm_conj] at h
  exact pow_le_one₀ (by positivity) h

/-- The exact real shift recurrence for the paired characteristic function. -/
theorem freeLogGammaPairCF_add_one {a : ℝ} (ha : 0 < a) (u : ℝ) :
    freeLogGammaPairCF (a+1) u = (1+u^2/a^2)*freeLogGammaPairCF a u := by
  let z := (a:ℂ)+(u:ℂ)*I
  have hz : z ≠ 0 := by intro hn; have h := congrArg Complex.re hn; simp [z] at h; linarith
  unfold freeLogGammaPairCF
  rw [show ((↑(a+1):ℂ)+(u:ℂ)*I) = z+1 by dsimp [z]; push_cast; ring,
    Complex.Gamma_add_one _ hz,Real.Gamma_add_one ha.ne',norm_mul,div_pow,mul_pow,mul_pow,
    show ‖z‖^2 = a^2+u^2 by dsimp [z]; rw [Complex.sq_norm,Complex.normSq_add_mul_I]]
  field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne']
  rfl

private theorem freeLogGammaPairCF_mul_pow_le {a b : ℝ} (ha : 0 < a) (u : ℝ) {j : ℕ}
    (hb : a+j ≤ b) :
    freeLogGammaPairCF a u*(1+u^2/b^2)^j ≤ freeLogGammaPairCF (a+j) u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ : a+(j:ℝ) ≤ b := by push_cast at hb; linarith
    have h₁ : 0 < a+(j:ℝ) := by positivity
    have h₂ : 0 < b := h₁.trans_le h₀
    have hf : u^2/b^2 ≤ u^2/(a+j)^2 :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by gcongr)
    have hl : 1+u^2/b^2 ≤ 1+u^2/(a+j)^2 := by linarith
    rw [Nat.cast_succ, ← add_assoc,freeLogGammaPairCF_add_one h₁,pow_succ,← mul_assoc]
    exact (mul_le_mul (ih h₀) hl (by positivity) (freeLogGammaPairCF_nonneg _ _)).trans_eq
      (mul_comm _ _)

/-- A rational Fourier envelope for any number of free pairs. The ratio
`m*j/(a+j)^2` is bounded away from zero on every positive macroscopic subinterval. -/
theorem freeLogGammaPairCF_pow_le_inv_quadratic {a : ℝ} (ha : 0 < a) (u : ℝ) (m j : ℕ) :
    freeLogGammaPairCF a u^m ≤ (1+((m:ℝ)*j/(a+j)^2)*u^2)⁻¹ := by
  let c := 1+u^2/(a+j)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hstep : freeLogGammaPairCF a u*c^j ≤ 1 :=
    (freeLogGammaPairCF_mul_pow_le ha u le_rfl).trans (freeLogGammaPairCF_le_one (by positivity) u)
  have hp := pow_le_pow_left₀ (mul_nonneg (freeLogGammaPairCF_nonneg _ _) (pow_nonneg hc.le _)) hstep m
  rw [mul_pow,← pow_mul,one_pow] at hp
  have hq := one_add_mul_le_pow ((by norm_num : (-2:ℝ) ≤ 0).trans
    (show 0 ≤ u^2/(a+j)^2 by positivity)) (j*m)
  have he : 1+((m:ℝ)*j/(a+j)^2)*u^2 = 1+(↑(j*m):ℝ)*(u^2/(a+j)^2) := by push_cast; ring
  rw [he]
  rw [← one_div]
  apply (le_div_iff₀ (by positivity)).2
  exact (mul_le_mul_of_nonneg_left hq (pow_nonneg (freeLogGammaPairCF_nonneg _ _) _)).trans hp

end HalfSpaceKPZ.Polymer
