import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # A nonnegative decreasing potential gives a genuine tail L1 estimate -/
namespace AggarwalHuang
open Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem integral_norm_le_of_potential_derivative
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (g : ℝ → ℂ) (f f' : ℝ → ℝ)
    (hg : ContinuousOn g (Ici a)) (hf : ContinuousOn f (Ici a))
    (hf' : ContinuousOn f' (Ici a)) (hD : ∀ q : ℝ,a < q → HasDerivAt f (f' q) q)
    (hNonneg : ∀ q ∈ Ici a,0 ≤ f q)
    (hDom : ∀ q ∈ Ici a,‖g q‖ ≤ C*(-f' q)) :
    (∫ q in a..b,‖g q‖) ≤ C*f a := by
  have hGI : IntervalIntegrable (fun q => ‖g q‖) volume a b :=
    ((hg.norm.mono (fun _ hq => hq.1)).intervalIntegrable_of_Icc hab)
  have hDI : IntervalIntegrable f' volume a b :=
    ((hf'.mono (fun _ hq => hq.1)).intervalIntegrable_of_Icc hab)
  have hFTC : (∫ q in a..b,f' q)=f b-f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf.mono (fun _ hq => hq.1))
      (fun q hq => hD q hq.1) hDI
  have hBound := intervalIntegral.integral_mono_on hab hGI (hDI.neg.const_mul C)
    (fun q hq => hDom q hq.1)
  simp only [Pi.neg_apply] at hBound
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,hFTC] at hBound
  exact hBound.trans (by nlinarith only [mul_nonneg hC (hNonneg b hab)])

theorem integrableOn_Ioi_and_integral_norm_le_of_potential_derivative
    {a C : ℝ} (hC : 0 ≤ C)
    (g : ℝ → ℂ) (f f' : ℝ → ℝ)
    (hg : ContinuousOn g (Ici a)) (hf : ContinuousOn f (Ici a))
    (hf' : ContinuousOn f' (Ici a)) (hD : ∀ q : ℝ,a < q → HasDerivAt f (f' q) q)
    (hNonneg : ∀ q ∈ Ici a,0 ≤ f q)
    (hDom : ∀ q ∈ Ici a,‖g q‖ ≤ C*(-f' q)) :
    IntegrableOn g (Ioi a) volume ∧ (∫ q in Ioi a,‖g q‖) ≤ C*f a := by
  have hLocal (b : ℝ) : IntegrableOn g (Ioc a b) volume :=
    ((hg.mono (fun _ hq => hq.1)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hBound (b : ℝ) (hab : a ≤ b) : (∫ q in a..b,‖g q‖) ≤ C*f a :=
    integral_norm_le_of_potential_derivative hab hC g f f' hg hf hf' hD hNonneg hDom
  have hEventually : ∀ᶠ b : ℝ in atTop,(∫ q in a..b,‖g q‖) ≤ C*f a :=
    (eventually_ge_atTop a).mono (fun _ hb => hBound _ hb)
  have hI : IntegrableOn g (Ioi a) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (C*f a) a hLocal (b:=id) tendsto_id hEventually
  have hLimit := intervalIntegral_tendsto_integral_Ioi a hI.norm (b:=id) tendsto_id
  exact ⟨hI,le_of_tendsto hLimit hEventually⟩

end
end AggarwalHuang
