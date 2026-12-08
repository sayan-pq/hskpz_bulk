import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The expectation comparison in Lemma 15.6

The approximate boundary-removal coupling bounds the difference of
the means. The monotone coupling then gives the absolute gap bound by
Markov's inequality, with the constrained bridge above the free one.
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal

noncomputable section

private theorem integral_le_of_approximation_on_event
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) {S : Set X} (hS : MeasurableSet S)
    {e : ℝ} (he : 0 ≤ e) (hSmall : ∀ x ∈ S, f x ≤ e) :
    (∫ x, f x ∂μ) ≤ e + Real.sqrt (μ.real Sᶜ)*Real.sqrt (∫ x, f x^2 ∂μ) := by
  have hI := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [← integral_add_compl hS hI]
  apply add_le_add
  · have hg : Integrable (S.indicator (fun _ => e)) μ := (integrable_const e).indicator hS
    rw [← integral_indicator hS]
    refine (integral_mono (hI.indicator hS) hg ?_).trans ?_
    · intro x
      by_cases hx : x ∈ S
      · simpa only [indicator_of_mem hx] using hSmall x hx
      · simp only [indicator_of_notMem hx,le_rfl]
    · rw [integral_indicator_const _ hS,smul_eq_mul]
      have hμ : μ.real S ≤ 1 := by
        calc
          μ.real S ≤ μ.real univ := measureReal_mono (subset_univ _)
          _ = 1 := by simp
      exact mul_le_of_le_one_left he hμ
  · let g := Sᶜ.indicator (fun _ : X => (1:ℝ))
    have hg : MemLp g 2 μ := (memLp_const (1:ℝ)).indicator hS.compl.nullMeasurableSet
    have hTwo : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    have hF : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by simpa using hf
    have hG : MemLp g (ENNReal.ofReal (2:ℝ)) μ := by simpa using hg
    have heq (x : X) : Sᶜ.indicator f x = g x*f x := by
      by_cases hx : x ∈ Sᶜ <;> simp [g,hx]
    have hNorm (x : X) : g x*f x ≤ ‖g x‖*‖f x‖ := by
      rw [← norm_mul,Real.norm_eq_abs]
      exact le_abs_self _
    have hJ : Integrable (fun x => ‖g x‖*‖f x‖) μ :=
      hg.norm.integrable_mul hf.norm
    rw [← integral_indicator hS.compl]
    refine (integral_mono (hI.indicator hS.compl) hJ (fun x => (heq x).le.trans (hNorm x))).trans ?_
    have h := integral_mul_norm_le_Lp_mul_Lq hTwo hG hF
    have hPow (x : X) : ‖g x‖^(2:ℝ) = Sᶜ.indicator (fun _ => (1:ℝ)) x := by
      by_cases hx : x ∈ Sᶜ <;> simp [g,hx]
    have hSq (x : X) : ‖f x‖^(2:ℝ) = f x^2 := by
      calc
        _ = ‖f x‖^(2:ℕ) := by rw [← Real.rpow_natCast]; norm_num
        _ = _ := by rw [Real.norm_eq_abs,sq_abs]
    simp_rw [hPow,hSq] at h
    rw [integral_indicator_const _ hS.compl,smul_eq_mul,mul_one] at h
    simpa only [Real.sqrt_eq_rpow, one_div] using h

theorem measureReal_large_gap_le_of_approximate_and_monotone_couplings
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ι : Type*} [Fintype ι]
    {μ ν : Measure (X × Y)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hX : μ.map Prod.fst = ν.map Prod.fst) (hY : μ.map Prod.snd = ν.map Prod.snd)
    {x : ι → X → ℝ} {y : ι → Y → ℝ}
    (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (hxI : ∀ i, Integrable (x i) (μ.map Prod.fst))
    (hyI : ∀ i, Integrable (y i) (μ.map Prod.snd))
    (hOrder : ∀ i, ∀ᵐ p ∂μ, y i p.2 ≤ x i p.1)
    {S : Set (X × Y)} (hS : MeasurableSet S)
    {e K τ : ℝ} (he : 0 ≤ e) (hτ : 0 < τ)
    (hSmall : ∀ p ∈ S, ∀ i, x i p.1-y i p.2 ≤ e)
    (hL2 : ∀ i, MemLp (fun p => x i p.1-y i p.2) 2 ν)
    (hMoment : ∀ i, (∫ p, (x i p.1-y i p.2)^2 ∂ν) ≤ K) :
    μ.real {p | ∃ i, τ < |x i p.1-y i p.2|} ≤
      (Fintype.card ι:ℝ) * ((e+Real.sqrt (ν.real Sᶜ)*Real.sqrt K)/τ) := by
  let f (i : ι) (p : X × Y) := x i p.1-y i p.2
  have hMean (i : ι) : (∫ p, f i p ∂μ) = ∫ p, f i p ∂ν := by
    have hxμ := (hxI i).comp_measurable measurable_fst
    have hyμ := (hyI i).comp_measurable measurable_snd
    have hxν := (show Integrable (x i) (ν.map Prod.fst) by rw [← hX]; exact hxI i).comp_measurable measurable_fst
    have hyν := (show Integrable (y i) (ν.map Prod.snd) by rw [← hY]; exact hyI i).comp_measurable measurable_snd
    change (∫ p,(x i ∘ Prod.fst) p-(y i ∘ Prod.snd) p ∂μ) =
      ∫ p,(x i ∘ Prod.fst) p-(y i ∘ Prod.snd) p ∂ν
    rw [integral_sub hxμ hyμ,integral_sub hxν hyν]
    simp only [Function.comp_apply]
    rw [← integral_map (μ := μ) measurable_fst.aemeasurable (hx i).aestronglyMeasurable,
      ← integral_map (μ := μ) measurable_snd.aemeasurable (hy i).aestronglyMeasurable,
      ← integral_map (μ := ν) measurable_fst.aemeasurable (hx i).aestronglyMeasurable,
      ← integral_map (μ := ν) measurable_snd.aemeasurable (hy i).aestronglyMeasurable,
      hX,hY]
  have hFn (i : ι) : 0 ≤ᵐ[μ] f i := (hOrder i).mono fun p hp => sub_nonneg.mpr hp
  have hInt (i : ι) : Integrable (f i) μ :=
    ((hxI i).comp_measurable measurable_fst).sub ((hyI i).comp_measurable measurable_snd)
  have hBound (i : ι) :
      (∫ p, f i p ∂μ) ≤ e+Real.sqrt (ν.real Sᶜ)*Real.sqrt K := by
    rw [hMean]
    exact (integral_le_of_approximation_on_event (hL2 i) hS he (fun p hp => hSmall p hp i)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hMoment i))
        (Real.sqrt_nonneg _)) _)
  have hGap (i : ι) : μ.real {p | τ < |f i p|} ≤
      (e+Real.sqrt (ν.real Sᶜ)*Real.sqrt K)/τ := by
    have hSet : {p | τ < |f i p|} =ᵐ[μ] {p | τ < f i p} := by
      filter_upwards [hFn i] with p hp
      change (τ < |f i p|) ↔ (τ < f i p)
      rw [abs_of_nonneg hp]
    change (μ {p | τ < |f i p|}).toReal ≤ _
    rw [measure_congr hSet]
    apply (le_div_iff₀ hτ).mpr
    refine ((mul_le_mul_of_nonneg_right
      (measureReal_mono (show {p | τ < f i p} ⊆ {p | τ ≤ f i p} from
        fun p hp => show τ ≤ f i p from (show τ < f i p from hp).le))
      hτ.le).trans ?_).trans (hBound i)
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (hFn i) (hInt i) τ
  have hSet : {p : X × Y | ∃ i, τ < |f i p|} = ⋃ i, {p | τ < |f i p|} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion]
  change μ.real {p | ∃ i, τ < |f i p|} ≤ _
  rw [hSet]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => hGap i).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end

end AggarwalHuang
