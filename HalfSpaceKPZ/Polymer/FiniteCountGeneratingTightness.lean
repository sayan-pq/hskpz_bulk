module

public import HalfSpaceKPZ.Polymer.FiniteCountGeneratingLaw
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Upper count tails from probability generating functions -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The generating function of the sum of a finite vector of counts. -/
@[expose] def countSumGenerating {k : ℕ} (μ : Measure (Fin k → ℕ)) (z : ℝ) : ℝ :=
  ∫ x, z^(∑ i, x i) ∂μ

theorem countSumGenerating_eq_joint_diagonal {k : ℕ} (μ : Measure (Fin k → ℕ)) (z : ℝ) :
    countSumGenerating μ z = ∫ x, ∏ i, z^(x i) ∂μ := by
  simp only [countSumGenerating,prod_pow_eq_pow_sum]

/-- A bound on the constant-mark generating function controls the total
count tail uniformly in the number of possible particles. -/
theorem real_measure_countSum_ge_le_generating {k : ℕ} (μ : Measure (Fin k → ℕ))
    [IsProbabilityMeasure μ] {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (N : ℕ) :
    (1-z^N)*μ.real {x | N ≤ ∑ i, x i} ≤ 1-countSumGenerating μ z := by
  let A : Set (Fin k → ℕ) := {x | N ≤ ∑ i, x i}
  let g (x : Fin k → ℕ) := z^(∑ i, x i)
  have mA : MeasurableSet A := Set.to_countable A |>.measurableSet
  have hg : Integrable g μ := (integrable_const (1:ℝ)).mono'
    (measurable_of_countable g).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      unfold g
      rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
      exact pow_le_one₀ hz.1 hz.2)
  have hm (x : Fin k → ℕ) : A.indicator (fun _ ↦ 1-z^N) x ≤ 1-g x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,sub_le_sub_iff_left]
      change z^(∑ i, x i) ≤ z^N
      have hN : N ≤ ∑ i, x i := hx
      rw [show (∑ i, x i) = N+((∑ i, x i)-N) by omega,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hz.1 _) (pow_le_one₀ hz.1 hz.2)
    · rw [indicator_of_notMem hx,sub_nonneg]
      exact pow_le_one₀ hz.1 hz.2
  have h := integral_mono ((integrable_const (1-z^N)).indicator mA)
    ((integrable_const (1:ℝ)).sub hg) hm
  rw [integral_indicator mA,integral_const] at h
  change (μ.restrict A).real univ*(1-z^N) ≤ ∫ x, 1-g x ∂μ at h
  have hA : (μ.restrict A).real univ = μ.real A := by
    unfold Measure.real
    rw [Measure.restrict_apply_univ]
  rw [hA,integral_sub (integrable_const 1) hg,integral_const] at h
  simpa [A,g,countSumGenerating,Measure.real,mul_comm] using h

/-- Convergence of the diagonal generating functions, with limit tending
to one as the mark tends to one, yields uniform eventual tightness of
the total counts. -/
theorem eventually_real_measure_countSum_ge_le_of_generating {k : ℕ}
    (μ : ℕ → Measure (Fin k → ℕ)) (hμ : ∀ n, IsProbabilityMeasure (μ n)) (G : ℝ → ℝ)
    (hG : ∀ z ∈ Ioo (0:ℝ) 1, Tendsto (fun n ↦ countSumGenerating (μ n) z) atTop (𝓝 (G z)))
    (hOne : Tendsto G (𝓝[<] 1) (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n in atTop, (μ n).real {x | N ≤ ∑ i, x i} ≤ ε := by
  have h0 : ∀ᶠ z : ℝ in 𝓝[<] 1, 0 < z := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have h1 : ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 := self_mem_nhdsWithin
  have hG₀ := hOne.eventually_const_lt (show 1-ε/4 < 1 by linarith)
  obtain ⟨z,hz₀,hz₁,hzG⟩ := (h0.and (h1.and hG₀)).exists
  have hPow := (tendsto_pow_atTop_nhds_zero_of_lt_one hz₀.le hz₁).eventually_lt_const
    (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨M,hM⟩ := hPow.exists
  refine ⟨M,?_⟩
  filter_upwards [(hG z ⟨hz₀,hz₁⟩).eventually_const_lt hzG] with n hn
  let _ := hμ n
  have hTail := real_measure_countSum_ge_le_generating (μ n) ⟨hz₀.le,hz₁.le⟩ M
  have hP : (1/2:ℝ)*(μ n).real {x | M ≤ ∑ i, x i} ≤
      (1-z^M)*(μ n).real {x | M ≤ ∑ i, x i} :=
    mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  linarith [hP.trans hTail]

end HalfSpaceKPZ.Polymer
