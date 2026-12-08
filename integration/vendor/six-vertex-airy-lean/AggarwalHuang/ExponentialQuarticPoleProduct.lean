import AggarwalHuang.ExponentialQuarticPoleMoment

/-! # Factorized far-contour pole moments in two and three variables -/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem integral_exponentialQuarticPoleWeight_nonneg {ε : ℝ} (hε : 0 < ε) :
    0 ≤ ∫ q in Ioi ε,exponentialQuarticPoleWeight q := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  exact exponentialQuarticPoleWeight_nonneg (hε.trans hq).le

theorem integrable_and_integral_exponentialQuarticPoleWeight_two {P : ℝ} (hP : 2 ≤ P) :
    let ν := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    let K (p : ℝ×ℝ) := exponentialQuarticPoleWeight p.1*exponentialQuarticPoleWeight p.2
    Integrable K (ν.prod ν) ∧ 0 ≤ (∫ p,K p ∂ν.prod ν) ∧
      (∫ p,K p ∂ν.prod ν) ≤ (182*Real.log P)^2 := by
  intro ν K
  have hε : 0 < (P^2)⁻¹ := by have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP;positivity
  have hI := integrableOn_exponentialQuarticPoleWeight hε
  have hJ := integral_exponentialQuarticPoleWeight_le_log hP
  have hJN := integral_exponentialQuarticPoleWeight_nonneg hε
  refine ⟨hI.mul_prod hI,?_,?_⟩
  · dsimp only [K]
    rw [integral_prod_mul]
    exact mul_self_nonneg _
  · dsimp only [K]
    rw [integral_prod_mul]
    have hLog : 0 ≤ Real.log P := Real.log_nonneg ((by norm_num : (1:ℝ)≤2).trans hP)
    have h := mul_le_mul hJ hJ hJN (by positivity : 0 ≤ 182*Real.log P)
    simpa only [ν,pow_two] using h

theorem integrable_and_integral_exponentialQuarticPoleWeight_three {P : ℝ} (hP : 2 ≤ P) :
    let ν := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    let K (p : ℝ×(ℝ×ℝ)) :=
      exponentialQuarticPoleWeight p.1*(exponentialQuarticPoleWeight p.2.1*exponentialQuarticPoleWeight p.2.2)
    Integrable K (ν.prod (ν.prod ν)) ∧ 0 ≤ (∫ p,K p ∂ν.prod (ν.prod ν)) ∧
      (∫ p,K p ∂ν.prod (ν.prod ν)) ≤ (182*Real.log P)^3 := by
  intro ν K
  have hε : 0 < (P^2)⁻¹ := by have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP;positivity
  have hI := integrableOn_exponentialQuarticPoleWeight hε
  have hJ := integral_exponentialQuarticPoleWeight_le_log hP
  have hJN := integral_exponentialQuarticPoleWeight_nonneg hε
  obtain ⟨hII,hIIN,hIIB⟩ := integrable_and_integral_exponentialQuarticPoleWeight_two hP
  refine ⟨hI.mul_prod hII,?_,?_⟩
  · dsimp only [K]
    rw [integral_prod_mul exponentialQuarticPoleWeight
      (fun p : ℝ×ℝ => exponentialQuarticPoleWeight p.1*exponentialQuarticPoleWeight p.2)]
    exact mul_nonneg hJN hIIN
  · dsimp only [K]
    rw [integral_prod_mul exponentialQuarticPoleWeight
      (fun p : ℝ×ℝ => exponentialQuarticPoleWeight p.1*exponentialQuarticPoleWeight p.2)]
    have hLog : 0 ≤ Real.log P := Real.log_nonneg ((by norm_num : (1:ℝ)≤2).trans hP)
    have h := mul_le_mul hJ hIIB hIIN (by positivity : 0 ≤ 182*Real.log P)
    exact h.trans_eq (by ring)

end
end AggarwalHuang
