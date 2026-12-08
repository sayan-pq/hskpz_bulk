import SixVertexJams.ArcticHeightTails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace SixVertexJams.WindowLowerTail

open Set Spectral Filter
open scoped BigOperators Topology

noncomputable section

theorem probabilityOnConfigurations_exists_le {N : ℕ} {ι : Type*} [Fintype ι]
    (W : Weights) (E : ι → Configuration N → Prop) :
    probabilityOnConfigurations W (fun σ => ∃ i, E i σ) ≤
      ∑ i, probabilityOnConfigurations W (E i) := by
  classical
  rw [probabilityOnConfigurations_eq_sum]
  simp_rw [probabilityOnConfigurations_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro σ _
  have hNonneg (i : ι) : 0 ≤ (if E i σ then Configuration.probability W σ else 0) :=
    ite_nonneg (Configuration.probability_pos W σ).le le_rfl
  by_cases h : ∃ i, E i σ
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    simpa only [if_pos hi] using Finset.single_le_sum (fun k _ => hNonneg k) (Finset.mem_univ i)
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun i _ => hNonneg i)

/-- The integer rows with an above-tolerance macroscopic shape error. -/
def integerShapeDeviation (P : Parameters) {n : ℕ} (I : Set ℝ) (ε : ℝ)
    (σ : Configuration (n + 1)) : Prop :=
  ∃ j : Fin (n + 1),
    let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
    y ∈ I ∧ ε < |(outerPosition σ (j.val + 1) : ℝ) / (n + 1 : ℝ) - arcticGraph P y|

/-- The finite lattice estimate of Corollary 5.8. -/
theorem integerShapeDeviation_probability_le (P : Parameters) (I : Set ℝ)
    {C c : ℝ} (hC : 0 < C) (hTail : ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
      y ∈ I → 0 ≤ M →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        M * Q ≤ |(outerPosition σ (j.val + 1) : ℝ) - (n + 1 : ℝ) * arcticGraph P y|) ≤
        C * Real.exp (-c * (M * Real.sqrt M))) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    probabilityOnConfigurations P.weights (integerShapeDeviation (n := n) P I ε) ≤
      C * (n + 1 : ℝ) * Real.exp (-c * (ε * Real.sqrt ε) * (n + 1 : ℝ)) := by
  classical
  let N : ℝ := n + 1
  let Q := N ^ (1 / 3 : ℝ)
  let M := ε * Q ^ 2
  let y (j : Fin (n + 1)) := ((j.val + 1 : ℕ) : ℝ) / N
  let E (j : Fin (n + 1)) (σ : Configuration (n + 1)) := y j ∈ I ∧
        ε < |(outerPosition σ (j.val + 1) : ℝ) / N - arcticGraph P (y j)|
  have hN : 0 < N := by positivity
  have hQ : 0 < Q := by positivity
  have hQ3 : Q ^ 3 = N := by
    obtain ⟨_, h⟩ := cubeRoot_of_positive_nat (Nat.succ_pos n)
    simpa only [Q, N, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using h
  have hM : 0 ≤ M := by positivity
  have hMQ : M * Q = ε * N := by unfold M; rw [mul_assoc, ← pow_succ, hQ3]
  have hExp : M * Real.sqrt M = ε * Real.sqrt ε * N := by
    dsimp only [M]
    rw [Real.sqrt_mul hε.le, Real.sqrt_sq hQ.le, ← hQ3]
    ring
  let K := C * Real.exp (-c * (ε * Real.sqrt ε) * N)
  refine (probabilityOnConfigurations_exists_le P.weights E).trans ?_
  have hEach : ∀ j : Fin (n + 1), probabilityOnConfigurations P.weights (E j) ≤ K := by
    intro j
    by_cases hy : y j ∈ I
    · refine (probabilityOnConfigurations_mono P.weights
        (F := fun σ : Configuration (n + 1) => M * Q ≤
          |(outerPosition σ (j.val + 1) : ℝ) - N * arcticGraph P (y j)|) ?_).trans ?_
      · intro σ hσ
        have hEq : (outerPosition σ (j.val + 1) : ℝ) / N - arcticGraph P (y j) =
            ((outerPosition σ (j.val + 1) : ℝ) - N * arcticGraph P (y j)) / N := by field_simp
        have h := hσ.2
        rw [hEq, abs_div, abs_of_pos hN] at h
        rw [hMQ]
        exact ((lt_div_iff₀ hN).mp h).le
      · have h := hTail n j M hy hM
        rw [hExp, ← mul_assoc] at h
        exact h
    · rw [probabilityOnConfigurations_eq_zero _ _ (fun σ h => hy h.1)]
      positivity
  calc
    _ ≤ ∑ _j : Fin (n + 1), K := Finset.sum_le_sum fun j _ => hEach j
    _ = _ := by simp [K, N]; ring

/-- The finite shape estimate tends to zero for fixed tolerance. -/
theorem integerShapeDeviation_tendsto_zero (P : Parameters) (I : Set ℝ) {ε C c : ℝ}
    (hε : 0 < ε) (hc : 0 < c)
    (hTail : ∀ n : ℕ, probabilityOnConfigurations P.weights
      (integerShapeDeviation (n := n) P I ε) ≤
        C * (n + 1 : ℝ) * Real.exp (-c * (ε * Real.sqrt ε) * (n + 1 : ℝ))) :
    Tendsto (fun n : ℕ => probabilityOnConfigurations P.weights
      (integerShapeDeviation (n := n) P I ε)) atTop (𝓝 0) := by
  have hb : 0 < c * (ε * Real.sqrt ε) := by positivity
  have hR : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have ht0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hb).comp hR
  have ht : Tendsto (fun n : ℕ => C * (n + 1 : ℝ) *
      Real.exp (-c * (ε * Real.sqrt ε) * (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, neg_mul, mul_assoc, mul_zero] using tendsto_const_nhds.mul ht0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => ?_) hTail
  classical
  rw [probabilityOnConfigurations_eq_sum]
  exact Finset.sum_nonneg fun σ _ => ite_nonneg (Configuration.probability_pos P.weights σ).le le_rfl

end

end SixVertexJams.WindowLowerTail
