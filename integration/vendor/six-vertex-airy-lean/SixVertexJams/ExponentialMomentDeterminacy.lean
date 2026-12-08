import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Moment determinacy with an exponential norm bound
-/

namespace SixVertexJams

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section

private theorem eventuallyEq_of_analyticAt_iteratedDeriv {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hJets : ∀ n : ℕ, iteratedDeriv n F 0 = iteratedDeriv n G 0) :
    F =ᶠ[𝓝 0] G := by
  obtain ⟨P,r,hP⟩ := hF
  obtain ⟨Q,s,hQ⟩ := hG
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hP.r_pos, Metric.eball_mem_nhds (0 : ℂ) hQ.r_pos]
    with w hwP hwQ
  have hTerm (n : ℕ) : P n (fun _ : Fin n => w) = Q n (fun _ : Fin n => w) := by
    have hp := hP.factorial_smul (y := w) n
    have hq := hQ.factorial_smul (y := w) n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,hJets] at hp
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at hq
    rw [nsmul_eq_mul] at hp hq
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (hp.trans hq.symm)
  have hSumP := hP.hasSum hwP
  have hSumQ := hQ.hasSum hwQ
  simp only [zero_add] at hSumP hSumQ
  rw [← funext hTerm] at hSumQ
  exact hSumP.unique hSumQ

private theorem mem_interior_integrableExpSet_of_norm_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {c : ℝ} (hc : 0 < c) (hμ : Integrable (fun x : E => Real.exp (c*‖x‖)) μ)
    (L : StrongDual ℝ E) :
    Ioo (-(c/(‖L‖+1))) (c/(‖L‖+1)) ⊆ interior (integrableExpSet (fun x : E => L x) μ) := by
  let d := c/(‖L‖+1)
  have hd : 0 < d := div_pos hc (by positivity)
  have hCut : d*‖L‖ ≤ c := by
    have h := (div_mul_cancel₀ c (by positivity : (‖L‖+1) ≠ 0))
    change d*(‖L‖+1) = c at h
    linarith [mul_nonneg hd.le (show (0:ℝ) ≤ 1 by norm_num)]
  have h : Ioo (-d) d ⊆ integrableExpSet (fun x : E => L x) μ := by
    intro t ht
    apply hμ.mono' (by fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have ht' : |t| ≤ d := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    calc
      _ ≤ |t*L x| := le_abs_self _
      _ = |t| * |L x| := abs_mul _ _
      _ ≤ d*(‖L‖*‖x‖) := by
        exact mul_le_mul ht' (by simpa only [Real.norm_eq_abs] using L.le_opNorm x) (abs_nonneg _) hd.le
      _ = (d*‖L‖)*‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCut (norm_nonneg _)
  have h' := interior_mono h
  rwa [isOpen_Ioo.interior_eq] at h'

/-- Equality of the moments of every continuous linear functional
determines a finite measure that has a positive exponential norm moment. -/
theorem measure_eq_of_linearMoments {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ} (hc : 0 < c)
    (hμ : Integrable (fun x : E => Real.exp (c*‖x‖)) μ)
    (hν : Integrable (fun x : E => Real.exp (c*‖x‖)) ν)
    (hMom : ∀ (L : StrongDual ℝ E) (n : ℕ),
      (∫ x, (L x)^n ∂μ) = ∫ x, (L x)^n ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  let d := c/(‖L‖+1)
  let S : Set ℂ := Complex.re ⁻¹' Ioo (-d) d
  let X : E → ℝ := fun x => L x
  have hd : 0 < d := div_pos hc (by positivity)
  have hμ' := mem_interior_integrableExpSet_of_norm_exp hc hμ L
  have hν' := mem_interior_integrableExpSet_of_norm_exp hc hν L
  have hA : AnalyticOnNhd ℂ (complexMGF X μ) S := fun _ hz => analyticAt_complexMGF (hμ' hz)
  have hB : AnalyticOnNhd ℂ (complexMGF X ν) S := fun _ hz => analyticAt_complexMGF (hν' hz)
  have h0 : (0 : ℂ) ∈ S := by
    change (0 : ℝ) ∈ Ioo (-d) d
    exact ⟨neg_lt_zero.mpr hd,hd⟩
  have hJet (n : ℕ) : iteratedDeriv n (complexMGF X μ) 0 = iteratedDeriv n (complexMGF X ν) 0 := by
    rw [iteratedDeriv_complexMGF (hμ' h0), iteratedDeriv_complexMGF (hν' h0)]
    simp only [zero_mul,Complex.exp_zero,mul_one,← Complex.ofReal_pow]
    rw [integral_complex_ofReal,integral_complex_ofReal,hMom L n]
  have hGerm := eventuallyEq_of_analyticAt_iteratedDeriv (hA 0 h0) (hB 0 h0) hJet
  have hConnected : IsPreconnected S := (convex_Ioo (-d) d |>.linear_preimage Complex.reLm).isPreconnected
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hA hB hConnected h0 hGerm
  have hI : Complex.I ∈ S := by
    change Complex.I.re ∈ Ioo (-d) d
    rw [Complex.I_re]
    exact ⟨neg_lt_zero.mpr hd,hd⟩
  have h := hEq hI
  simpa [complexMGF, charFunDual_apply, X, mul_comm] using h

end

end SixVertexJams
