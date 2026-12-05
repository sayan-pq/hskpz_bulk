module

public import HalfSpaceKPZ.Polymer.StationaryGammaPathSum
public import HalfSpaceKPZ.Polymer.GammaPowerMoments
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exponential moments of the stationary log-gamma initial profile -/

public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem ae_log_gamma_ratio_rpow {a b r : ℝ} (hb : 0 < b) :
    (fun z : ℝ × ℝ ↦ exp (r * (log z.2 - log z.1))) =ᵐ[(gammaMeasure a 1).prod (gammaMeasure b 1)]
      fun z ↦ (z.2 / z.1) ^ r := by
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  have hpos : ∀ᵐ z : ℝ × ℝ ∂(gammaMeasure a 1).prod (gammaMeasure b 1), 0 < z.1 ∧ 0 < z.2 := by
    have hm : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
      (measurable_fst measurableSet_Ioi).inter (measurable_snd measurableSet_Ioi)
    exact (Measure.ae_prod_iff_ae_ae hm).mpr ((gammaMeasure_ae_pos a).mono
      fun _ h₁ ↦ (gammaMeasure_ae_pos b).mono fun _ h₂ ↦ ⟨h₁,h₂⟩)
  filter_upwards [hpos] with z hz
  rw [rpow_def_of_pos (div_pos hz.2 hz.1), log_div hz.2.ne' hz.1.ne', mul_comm]

/-- The exponential moments of the spatial log increment are the two
gamma ratios in the stationarity limit. -/
theorem integral_exp_stationaryGammaLogIncrementLaw {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (har : 0 < a-r) (hbr : 0 < b+r) :
    Integrable (fun u ↦ exp (r*u)) (stationaryGammaLogIncrementLaw a b) ∧
    (∫ u, exp (r*u) ∂stationaryGammaLogIncrementLaw a b) =
      (Gamma (a-r) / Gamma a) * (Gamma (b+r) / Gamma b) := by
  let f (z : ℝ × ℝ) := log z.2 - log z.1
  have hm : Measurable f := by unfold f; fun_prop
  have hg : AEStronglyMeasurable (fun u : ℝ ↦ exp (r*u))
      (((gammaMeasure a 1).prod (gammaMeasure b 1)).map f) := by fun_prop
  have he := ae_log_gamma_ratio_rpow (r := r) (a := a) hb
  change Integrable _ (((gammaMeasure a 1).prod (gammaMeasure b 1)).map f) ∧
    (∫ u, exp (r*u) ∂((gammaMeasure a 1).prod (gammaMeasure b 1)).map f) = _
  refine ⟨(integrable_map_measure hg hm.aemeasurable).mpr
    ((integrable_gammaRatio_rpow ha hb har hbr).congr he.symm),?_⟩
  rw [integral_map hm.aemeasurable hg, integral_congr_ae he]
  exact integral_gammaRatio_rpow ha hb har hbr

/-- An explicit second moment for the exponential stationary increment. -/
theorem integral_exp_two_stationaryGammaLogIncrementLaw {a b : ℝ} (ha : 2 < a) (hb : 0 < b) :
    (∫ u, exp (2*u) ∂stationaryGammaLogIncrementLaw a b) =
      b*(b+1)/((a-1)*(a-2)) := by
  rw [(integral_exp_stationaryGammaLogIncrementLaw (r := 2) (by linarith : 0 < a) hb
    (by linarith) (by linarith)).2]
  have h₁ : Gamma (a-2) / Gamma a = 1/((a-1)*(a-2)) := by
    have h := integral_gamma_rpow (r := -(2 : ℝ)) (by linarith : 0 < a) (by linarith)
    have hx : (∫ x : ℝ, x ^ (-(2 : ℝ)) ∂gammaMeasure a 1) =
        (∫ x : ℝ, (x⁻¹)^2 ∂gammaMeasure a 1) := by
      simp only [rpow_neg_eq_inv_rpow,rpow_ofNat]
    rw [hx, integral_gamma_inv_sq ha] at h
    simpa only [← sub_eq_add_neg] using h.symm
  have h₂ : Gamma (b+2) / Gamma b = b*(b+1) := by
    have h : (∫ x : ℝ, x ^ 2 ∂gammaMeasure b 1) = Gamma (b+2) / Gamma b := by
      simpa only [rpow_ofNat] using integral_gamma_rpow (r := 2) hb (by positivity)
    rw [integral_gamma_sq hb] at h
    exact h.symm
  rw [h₁,h₂]
  ring

/-- Independent log increments give an exact power of the one-step
exponential moment for the partial sum along the stationary row. -/
theorem integral_exp_sum_stationaryGammaLogIncrementLaw {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (har : 0 < a-r) (hbr : 0 < b+r) (n : ℕ) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ stationaryGammaLogIncrementLaw a b)
    Integrable (fun u ↦ exp (r * ∑ j ∈ Finset.range n, u j)) μ ∧
    (∫ u, exp (r * ∑ j ∈ Finset.range n, u j) ∂μ) =
      ((Gamma (a-r) / Gamma a) * (Gamma (b+r) / Gamma b))^n := by
  let ν := stationaryGammaLogIncrementLaw a b
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let _ := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  have hm : Measurable (fun z : ℝ × ℝ ↦ log z.2 - log z.1) := by fun_prop
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let S := Finset.range n
  let f (u : S → ℝ) := ∏ j, exp (r*u j)
  have hf : Measurable f := by
    change Measurable (fun u : S → ℝ ↦ ∏ j, exp (r * u j))
    apply Finset.measurable_fun_prod
    intro j _
    have h : Measurable (fun u : S → ℝ ↦ u j) := measurable_pi_apply j
    exact (h.const_mul r).exp
  have hrestrict : Measurable (fun u : ℕ → ℝ ↦ S.restrict u) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  have he (u : ℕ → ℝ) : exp (r * ∑ j ∈ S, u j) = f (S.restrict u) := by
    rw [Finset.mul_sum, exp_sum]
    exact (Finset.prod_coe_sort S (fun j ↦ exp (r * u j))).symm
  obtain ⟨hi,h⟩ := integral_exp_stationaryGammaLogIncrementLaw ha hb har hbr
  have hmap : μ.map (fun u : ℕ → ℝ ↦ S.restrict u) = Measure.pi (fun _ : S ↦ ν) :=
    Measure.infinitePi_map_restrict (fun _ : ℕ ↦ ν)
  change Integrable _ μ ∧ (∫ u, exp (r * ∑ j ∈ S, u j) ∂μ) = _
  rw [show (fun u : ℕ → ℝ ↦ exp (r * ∑ j ∈ S, u j)) = f ∘ (fun u : ℕ → ℝ ↦ S.restrict u) from funext he]
  refine ⟨?_,?_⟩
  · have hi' : Integrable f (Measure.pi (fun _ : S ↦ ν)) :=
      Integrable.fintype_prod_dep (fun _ ↦ hi)
    rw [← hmap] at hi'
    exact (integrable_map_measure hf.aestronglyMeasurable hrestrict.aemeasurable).mp hi'
  · have he' : integral μ (f ∘ fun u : ℕ → ℝ ↦ S.restrict u) =
        ∫ u, f u ∂Measure.pi (fun _ : S ↦ ν) := by
      rw [← hmap]
      exact (integral_map (μ := μ) hrestrict.aemeasurable hf.aestronglyMeasurable).symm
    rw [he']
    change (∫ u : S → ℝ, ∏ j, exp (r*u j) ∂Measure.pi (fun _ : S ↦ ν)) = _
    rw [integral_fintype_prod_eq_prod (fun _ : S ↦ fun x : ℝ ↦ exp (r*x))]
    change (∏ _ : S, (∫ x, exp (r*x) ∂ν)) = _
    change (∏ _ : S, (∫ x, exp (r*x) ∂stationaryGammaLogIncrementLaw a b)) = _
    simp [h,S]

end HalfSpaceKPZ.Polymer
