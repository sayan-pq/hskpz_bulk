module

public import HalfSpaceKPZ.Polymer.OConnellYorOrderedOverlap
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Ordered moment formulas for bounded occupation times -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem isFiniteMeasure_oyJumpSimplex_restrict (n : ℕ) (s t : ℝ) :
    IsFiniteMeasure ((volume : Measure (Fin n → ℝ)).restrict (oyJumpSimplex n s t)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  have hSub : oyJumpSimplex n s t ⊆ Set.pi univ (fun _ ↦ Icc s t) :=
    fun u hu i _ ↦ Ioo_subset_Icc_self (hu.2 i)
  exact (measure_mono hSub).trans_lt (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc).measure_lt_top

theorem integrable_occupation_product {D : Type*} [MeasurableSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] (n : ℕ) (s t : ℝ) (A : D × ℝ → ℝ)
    (hA : Measurable A) {C : ℝ} (hC : ∀ d q, 0 ≤ A (d,q) ∧ A (d,q) ≤ C) :
    Integrable (fun p : D × (Fin n → ℝ) ↦ ∏ i, A (p.1,p.2 i))
      (μ.prod (volume.restrict (oyJumpSimplex n s t))) := by
  let ν : Measure (Fin n → ℝ) := volume.restrict (oyJumpSimplex n s t)
  have : IsFiniteMeasure ν := isFiniteMeasure_oyJumpSimplex_restrict n s t
  let H (p : D × (Fin n → ℝ)) := ∏ i, A (p.1,p.2 i)
  have hH : Measurable H := by
    apply Finset.univ.measurable_fun_prod
    intro i _
    exact hA.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  change Integrable H (μ.prod ν)
  apply (integrable_const ((max C 0)^n)).mono' hH.aestronglyMeasurable
  apply ae_of_all
  intro p
  have hNonneg : 0 ≤ H p := Finset.prod_nonneg fun i _ ↦ (hC p.1 (p.2 i)).1
  rw [Real.norm_of_nonneg hNonneg]
  calc
    H p ≤ ∏ _i : Fin n, max C 0 :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hC p.1 (p.2 i)).1) (fun i _ ↦
        (hC p.1 (p.2 i)).2.trans (le_max_left _ _))
    _ = (max C 0)^n := Fin.prod_const n _

/-- The factorial-normalized moment of the occupation time is the integral
of the joint occupation products over strictly ordered cut times. -/
theorem integral_pow_occupation_div_factorial_eq_ordered {D : Type*} [MeasurableSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] (n : ℕ) (s t : ℝ) (A : D × ℝ → ℝ)
    (hA : Measurable A) {C : ℝ} (hC : ∀ d q, 0 ≤ A (d,q) ∧ A (d,q) ≤ C) :
    (∫ d, (∫ q in Ioo s t, A (d,q))^n/(n.factorial:ℝ) ∂μ) =
      ∫ cut in oyJumpSimplex n s t, ∫ d, ∏ i, A (d,cut i) ∂μ := by
  let ν : Measure (Fin n → ℝ) := volume.restrict (oyJumpSimplex n s t)
  have : IsFiniteMeasure ν := isFiniteMeasure_oyJumpSimplex_restrict n s t
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo s t)) := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let H (p : D × (Fin n → ℝ)) := ∏ i, A (p.1,p.2 i)
  have hHI : Integrable H (μ.prod ν) := integrable_occupation_product μ n s t A hA hC
  have hMoment (d : D) : (∫ q in Ioo s t, A (d,q))^n/(n.factorial:ℝ) = ∫ cut, H (d,cut) ∂ν := by
    have hD : Measurable (fun q ↦ A (d,q)) := hA.comp (measurable_const.prodMk measurable_id)
    have hDI : IntegrableOn (fun q ↦ A (d,q)) (Ioo s t) :=
      (integrable_const C).mono' hD.aestronglyMeasurable (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (hC d q).1]
        exact (hC d q).2)
    exact (integral_oyJumpSimplex_prod n s t _ hD hDI).symm
  simp_rw [hMoment]
  exact (integral_prod H hHI).symm.trans (integral_prod_symm H hHI)

/-- A summable moment majorant bounds the mean exponential for every
bounded occupation variable. The deterministic bound can depend on the law. -/
theorem integral_exp_le_tsum_of_occupation_moments {D : Type*} [MeasurableSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] {A : D → ℝ} (hA : Measurable A) {C : ℝ}
    (hBound : ∀ᵐ d ∂μ, 0 ≤ A d ∧ A d ≤ C) (B : ℕ → ℝ) (hB : Summable B)
    (hMoment : ∀ n : ℕ, (∫ d, (A d)^n/(n.factorial:ℝ) ∂μ) ≤ B n) :
    (∫ d, Real.exp (A d) ∂μ) ≤ ∑' n, B n := by
  let M (n : ℕ) (d : D) := (A d)^n/(n.factorial:ℝ)
  have hM₀ (n : ℕ) : ∀ᵐ d ∂μ, 0 ≤ M n d := hBound.mono fun d hd ↦
    div_nonneg (pow_nonneg hd.1 _) (by positivity)
  have hM (n : ℕ) : Integrable (M n) μ := by
    have hMeas : Measurable (M n) := (hA.pow_const n).div_const _
    apply (integrable_const (C^n/(n.factorial:ℝ))).mono' hMeas.aestronglyMeasurable
    filter_upwards [hBound,hM₀ n] with d hd hNonneg
    rw [Real.norm_of_nonneg hNonneg]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hd.1 hd.2 _) (by positivity)
  have hEq (n : ℕ) : (∫ d, ‖M n d‖ ∂μ) = ∫ d, M n d ∂μ :=
    integral_congr_ae ((hM₀ n).mono fun d hd ↦ Real.norm_of_nonneg hd)
  have hSum : Summable (fun n ↦ ∫ d, ‖M n d‖ ∂μ) :=
    hB.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ (hEq n).trans_le (hMoment n)
  simp_rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  change (∫ d, ∑' n, M n d ∂μ) ≤ _
  rw [← integral_tsum_of_summable_integral_norm hM hSum]
  exact (hSum.congr hEq).tsum_le_tsum hMoment hB

end HalfSpaceKPZ.Polymer
