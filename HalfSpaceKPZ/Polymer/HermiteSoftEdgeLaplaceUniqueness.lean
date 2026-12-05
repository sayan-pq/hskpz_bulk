module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Local bilateral Laplace transforms determine finite spectral measures -/

noncomputable section

public section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem local_exp_integrability_subset_interior {μ : Measure ℝ} {a : ℝ}
    (h : ∀ t ∈ Ioo (-a) a, Integrable (fun x : ℝ => Real.exp (t*x)) μ) :
    Ioo (-a) a ⊆ interior (integrableExpSet id μ) := by
  apply interior_maximal _ isOpen_Ioo
  intro t ht
  exact h t ht

/-- A bilateral Laplace transform on an open interval about zero uniquely
specifies a finite measure on the line. -/
theorem measure_eq_of_local_mgf_id_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0 < a)
    (hμ : ∀ t ∈ Ioo (-a) a, Integrable (fun x : ℝ => Real.exp (t*x)) μ)
    (hν : ∀ t ∈ Ioo (-a) a, Integrable (fun x : ℝ => Real.exp (t*x)) ν)
    (he : EqOn (mgf id μ) (mgf id ν) (Ioo (-a) a)) : μ = ν := by
  let U := {z : ℂ | z.re ∈ Ioo (-a) a}
  have hA : AnalyticOnNhd ℂ (complexMGF id μ) U := analyticOnNhd_complexMGF.mono
    (fun _ hz => local_exp_integrability_subset_interior hμ hz)
  have hB : AnalyticOnNhd ℂ (complexMGF id ν) U := analyticOnNhd_complexMGF.mono
    (fun _ hz => local_exp_integrability_subset_interior hν hz)
  have hU : IsPreconnected U := ((convex_Ioo (-a) a).linear_preimage reLm).isPreconnected
  have h0 : (0:ℝ) ∈ Ioo (-a) a := ⟨by linarith,ha⟩
  have h0c : (0:ℂ) ∈ U := by simpa [U] using h0
  have hLoc : ∃ᶠ x : ℝ in 𝓝[≠] 0, complexMGF id μ x = complexMGF id ν x := by
    have hmem : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ∈ Ioo (-a) a :=
      (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0) (isOpen_Ioo.mem_nhds h0)
    exact (hmem.mono fun x hx => by rw [complexMGF_ofReal,complexMGF_ofReal,he hx]).frequently
  have hLoc' : ∃ᶠ z : ℂ in 𝓝[≠] 0, complexMGF id μ z = complexMGF id ν z := by
    rw [frequently_iff_seq_forall] at hLoc ⊢
    obtain ⟨s,hs,heq⟩ := hLoc
    refine ⟨fun n => (s n : ℂ),?_,heq⟩
    rw [tendsto_nhdsWithin_iff] at hs ⊢
    exact ⟨by simpa only [←Complex.ofReal_zero,tendsto_ofReal_iff] using hs.1,by simpa using hs.2⟩
  have hEq := hA.eqOn_of_preconnected_of_frequently_eq hB hU h0c hLoc'
  apply Measure.ext_of_charFun
  funext t
  have ht : (t:ℂ)*I ∈ U := by simpa [U,Complex.mul_re] using h0
  rw [←complexMGF_id_mul_I,←complexMGF_id_mul_I]
  exact hEq ht

/-- Two finite measures with finite exponential moments near zero and equal
power moments coincide. -/
theorem measure_eq_of_power_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0 < a)
    (hμ : ∀ t ∈ Ioo (-a) a, Integrable (fun x : ℝ => Real.exp (t*x)) μ)
    (hν : ∀ t ∈ Ioo (-a) a, Integrable (fun x : ℝ => Real.exp (t*x)) ν)
    (he : ∀ n : ℕ, (∫ x : ℝ, x^n ∂μ) = ∫ x : ℝ, x^n ∂ν) : μ = ν := by
  have h0 : (0:ℝ) ∈ Ioo (-a) a := ⟨by linarith,ha⟩
  have hA := hasFPowerSeriesAt_mgf (local_exp_integrability_subset_interior hμ h0)
  have hB := hasFPowerSeriesAt_mgf (local_exp_integrability_subset_interior hν h0)
  simp only [id_eq,zero_mul,Real.exp_zero,mul_one] at hA hB
  simp_rw [he] at hA
  have hNear : ∀ᶠ t in 𝓝 (0:ℝ), mgf id μ t = mgf id ν t := by
    filter_upwards [hA.eventually_hasSum,hB.eventually_hasSum] with t htμ htν
    simpa only [zero_add] using htμ.unique htν
  obtain ⟨ε,hε,hεb⟩ := Metric.mem_nhds_iff.1 hNear
  let c := min a ε
  have hc : 0 < c := lt_min ha hε
  have hc₁ : c ≤ a := min_le_left _ _
  have hc₂ : c ≤ ε := min_le_right _ _
  have hIncl : Ioo (-c) c ⊆ Ioo (-a) a := Ioo_subset_Ioo (neg_le_neg hc₁) hc₁
  apply measure_eq_of_local_mgf_id_eq hc (fun t ht => hμ t (hIncl ht)) (fun t ht => hν t (hIncl ht))
  intro t ht
  apply hεb
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact ⟨(neg_le_neg hc₂).trans_lt ht.1,ht.2.trans_le hc₂⟩

end HalfSpaceKPZ.Polymer
