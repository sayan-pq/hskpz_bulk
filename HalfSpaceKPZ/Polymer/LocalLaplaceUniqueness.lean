module

public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Bilateral Laplace uniqueness from an interval around zero -/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Equality of the integrable moment-generating functions on an open
interval containing zero determines the pushforward of finite measures. -/
theorem map_eq_of_integral_exp_mul_eq_near_zero {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (mX : AEMeasurable X μ) (mY : AEMeasurable Y ν)
    {δ : ℝ} (hδ : 0 < δ)
    (hX : ∀ t ∈ Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t*X x)) μ)
    (hY : ∀ t ∈ Ioo (-δ) δ, Integrable (fun y ↦ Real.exp (t*Y y)) ν)
    (hEq : ∀ t ∈ Ioo (-δ) δ, (∫ x, Real.exp (t*X x) ∂μ) =
      ∫ y, Real.exp (t*Y y) ∂ν) : μ.map X = ν.map Y := by
  let V : Set ℂ := re ⁻¹' Ioo (-δ) δ
  have hUX : Ioo (-δ) δ ⊆ interior (integrableExpSet X μ) :=
    isOpen_Ioo.subset_interior_iff.mpr (fun t ht ↦ hX t ht)
  have hUY : Ioo (-δ) δ ⊆ interior (integrableExpSet Y ν) :=
    isOpen_Ioo.subset_interior_iff.mpr (fun t ht ↦ hY t ht)
  have hA : AnalyticOnNhd ℂ (complexMGF X μ) V := analyticOnNhd_complexMGF.mono fun z hz ↦ hUX hz
  have hB : AnalyticOnNhd ℂ (complexMGF Y ν) V := analyticOnNhd_complexMGF.mono fun z hz ↦ hUY hz
  have hConv : Convex ℝ V := (convex_Ioo (-δ) δ).linear_preimage Complex.reLm
  have hz₀ : (0:ℂ) ∈ V := by simp [V,hδ]
  have hReal : ∃ᶠ t : ℝ in 𝓝[≠] 0, complexMGF X μ t = complexMGF Y ν t := by
    have hI : Ioo (-δ) δ ∈ 𝓝[≠] (0:ℝ) := nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) hδ)
    refine (Eventually.mono hI fun t ht ↦ ?_).frequently
    rw [complexMGF_ofReal,complexMGF_ofReal]
    exact congrArg Complex.ofReal (hEq t ht)
  have hComplex : ∃ᶠ z : ℂ in 𝓝[≠] 0, complexMGF X μ z = complexMGF Y ν z := by
    rw [frequently_iff_seq_forall] at hReal ⊢
    obtain ⟨s,hs,h⟩ := hReal
    refine ⟨fun n ↦ (s n:ℂ),?_,h⟩
    rw [tendsto_nhdsWithin_iff] at hs ⊢
    constructor
    · exact (Filter.tendsto_ofReal_iff).mpr hs.1
    · simpa using hs.2
  have hC := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hA hB hConv.isPreconnected hz₀ hComplex
  have inner_ne_zero (x : ℝ) (h : x ≠ 0) : innerₗ ℝ x ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨x,inner_self_ne_zero.mpr h⟩
  have h_cont : Continuous fun p : ℝ × ℝ ↦ innerₗ ℝ p.1 p.2 := continuous_inner
  apply MeasureTheory.ext_of_integral_char_eq continuous_probChar probChar_ne_one inner_ne_zero
    h_cont (fun w ↦ ?_)
  have h := hC (show (Multiplicative.toAdd w*Complex.I) ∈ V by
    simp [V,Complex.mul_re,hδ])
  simp_rw [complexMGF,mul_assoc,mul_comm I,← mul_assoc] at h
  simp only [BoundedContinuousFunction.char_apply,innerₗ_apply_apply,RCLike.inner_apply,
    conj_trivial,probChar_apply,ofReal_mul]
  rwa [integral_map mX (by fun_prop),integral_map mY (by fun_prop)]

end HalfSpaceKPZ.Polymer
