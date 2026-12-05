module

public import HalfSpaceKPZ.Polymer.NarrowWedgeBlockLaplace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Removing Gaussian tails in whole-line Laplace rewards -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Gaussian upper envelopes and one compact lower envelope give a
common truncation radius, independent of the inverse temperature. -/
theorem exists_laplaceReward_truncationRadius_of_parabolic_envelopes
    {a : ℝ} (ha : 0 < a) (U B : ℝ) :
    ∃ R ≥ (1:ℝ), ∀ r ≥ R, ∀ β ≥ (1:ℝ), ∀ f : ℝ → ℝ, Continuous f →
      (∀ x : ℝ, f x ≤ U-a*x^2) → (∀ x ∈ Icc (-1:ℝ) 1, -B ≤ f x) →
      (log (∫ x : ℝ, exp (β*f x))/β - log (∫ x in Icc (-r) r, exp (β*f x))/β)
        ∈ Icc 0 (log 2/β) := by
  let g (x : ℝ) := exp (-(a/2)*x^2)
  have ig : Integrable g := integrable_exp_neg_mul_sq (by positivity)
  let C := ∫ x, g x
  have hC : 0 ≤ C := integral_nonneg fun x ↦ (exp_pos _).le
  let R := max 1 (√(max 0 (2*(U+B+C)/a)))
  have hR : 1 ≤ R := le_max_left ..
  have hR₂ : U+B+C ≤ (a/2)*R^2 := by
    have hr : √(max 0 (2*(U+B+C)/a)) ≤ R := le_max_right ..
    have hs := pow_le_pow_left₀ (sqrt_nonneg _) hr 2
    rw [sq_sqrt (le_max_left _ _)] at hs
    have hA : 2*(U+B+C)/a ≤ R^2 := (le_max_right _ _).trans hs
    have hM := (div_le_iff₀ ha).mp hA
    linarith only [hM]
  refine ⟨R,hR,?_⟩
  intro r hr β hβ f cf hU hB
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR.trans hr)
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  have hβa : 0 < β*a := mul_pos hβ₀ ha
  let F (x : ℝ) := exp (β*f x)
  let I : Set ℝ := Icc (-r) r
  let W := ∫ x in I, F x
  let V := ∫ x in Iᶜ, F x
  have mI : MeasurableSet I := measurableSet_Icc
  have iF : Integrable F := by
    refine ((integrable_exp_neg_mul_sq hβa).const_mul (exp (β*U))).mono'
      (continuous_exp.comp ((continuous_const (y := β)).mul cf)).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_add]
    apply exp_le_exp.mpr
    have hx := mul_le_mul_of_nonneg_left (hU x) hβ₀.le
    change β*f x ≤ β*U+(-(β*a))*x^2
    linarith only [hx]
  have hNear : Icc (-1:ℝ) 1 ⊆ I := Icc_subset_Icc (by linarith [hR.trans hr]) (hR.trans hr)
  have hWL : 2*exp (-β*B) ≤ W := by
    have hL : (∫ _x in Icc (-1:ℝ) 1, exp (-β*B)) ≤ ∫ x in Icc (-1:ℝ) 1, F x := by
      apply setIntegral_mono_on (continuous_const.integrableOn_Icc) iF.integrableOn measurableSet_Icc
      intro x hx
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (hB x hx) hβ₀.le]
    have hM := setIntegral_mono_set iF.integrableOn (ae_of_all _ fun x ↦ (exp_pos (β*f x)).le)
      (Eventually.of_forall hNear)
    have hConst : (∫ _x in Icc (-1:ℝ) 1, exp (-β*B)) = 2*exp (-β*B) := by
      rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    exact (hConst ▸ hL).trans hM
  have hTail (x : ℝ) (hx : x ∈ Iᶜ) : F x ≤ exp (-β*B-C)*g x := by
    have hAbs : r ≤ |x| := by
      by_contra! h
      exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
    have hX : R^2 ≤ x^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (zero_le_one.trans hR) (hr.trans hAbs) 2
    have hX' : U+B+C ≤ (a/2)*x^2 := hR₂.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    unfold F g
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left (hU x) hβ₀.le
    have h2 := mul_le_mul_of_nonneg_left hX' hβ₀.le
    have h3 : C ≤ β*C := by nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) hC]
    have h4 : (a/2)*x^2 ≤ β*((a/2)*x^2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) (show 0 ≤ (a/2)*x^2 by positivity)]
    linarith only [h1,h2,h3,h4]
  have hV₁ : V ≤ exp (-β*B-C)*C := by
    refine (setIntegral_mono_on iF.integrableOn (ig.const_mul _).integrableOn mI.compl hTail).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral ig (ae_of_all _ (fun x ↦ (exp_pos _).le)))
      (exp_pos _).le
  have hV₂ : V ≤ W := by
    have hCexp : C ≤ exp C := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp C)
    have h := mul_le_mul_of_nonneg_left hCexp (exp_pos (-β*B-C)).le
    rw [← exp_add,sub_add_cancel] at h
    exact (hV₁.trans h).trans (by linarith only [hWL,exp_pos (-β*B)])
  have hW : 0 < W := (mul_pos two_pos (exp_pos _)).trans_le hWL
  have hV₀ : 0 ≤ V := integral_nonneg fun x ↦ (exp_pos _).le
  have hMass : W+V = ∫ x, F x := integral_add_compl mI iF
  have hLo : log W ≤ log (∫ x, F x) := log_le_log hW (hMass ▸ le_add_of_nonneg_right hV₀)
  have hHi : log (∫ x, F x) ≤ log 2+log W := by
    rw [← log_mul two_ne_zero hW.ne']
    exact log_le_log (hMass ▸ add_pos_of_pos_of_nonneg hW hV₀)
      (hMass ▸ (show W+V ≤ 2*W by linarith only [hV₂]))
  change 0 ≤ log (∫ x, F x)/β-log W/β ∧ _ ≤ log 2/β
  rw [← sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr hLo) hβ₀.le,
    (div_le_div_iff_of_pos_right hβ₀).mpr (by linarith only [hHi])⟩

end HalfSpaceKPZ.Polymer
