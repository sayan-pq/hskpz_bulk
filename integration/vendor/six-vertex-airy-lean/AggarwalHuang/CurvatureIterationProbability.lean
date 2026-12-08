import AggarwalHuang.CurvatureLemma175
import Mathlib.MeasureTheory.Measure.Real

/-!
# The probability induction for Lemma 17.10
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

theorem measure_compl_curvatureIteration_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E P A C : ℕ → Set Ω) {ε : ℝ≥0∞} {K : ℕ}
    (hSubset : ∀ k ≤ K, P k ⊆ E k) (hBase : μ (P 0)ᶜ ≤ ε)
    (hNext : ∀ k < K, P (k+1) = A (k+1) ∩ C (k+1))
    (hA : ∀ k < K, μ (E k \ A (k+1)) ≤ 2*ε)
    (hC : ∀ k < K, μ (A (k+1) \ C (k+1)) ≤ ε) :
    ∀ k ≤ K, μ (P k)ᶜ ≤ (1+3*k:ℕ)*ε := by
  intro k hk
  induction k with
  | zero => simpa using hBase
  | succ k ih =>
    have hk' : k < K := by omega
    have hPrev := ih (by omega)
    have hIncl : (P (k+1))ᶜ ⊆ (E k)ᶜ ∪ ((E k \ A (k+1)) ∪ (A (k+1) \ C (k+1))) := by
      intro ω hω
      by_cases hE : ω ∈ E k
      · by_cases hA : ω ∈ A (k+1)
        · right
          right
          refine ⟨hA,?_⟩
          intro hC
          apply hω
          rw [hNext k hk']
          exact ⟨hA,hC⟩
        · exact Or.inr (Or.inl ⟨hE,hA⟩)
      · exact Or.inl hE
    have hPrevE : μ (E k)ᶜ ≤ (1+3*k:ℕ)*ε :=
      (measure_mono (compl_subset_compl.mpr (hSubset k (by omega)))).trans hPrev
    calc
      _ ≤ μ ((E k)ᶜ ∪ ((E k \ A (k+1)) ∪ (A (k+1) \ C (k+1)))) := measure_mono hIncl
      _ ≤ μ (E k)ᶜ+(μ (E k \ A (k+1))+μ (A (k+1) \ C (k+1))) :=
        (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ ≤ (1+3*k:ℕ)*ε+(2*ε+ε) := add_le_add hPrevE (add_le_add (hA k hk') (hC k hk'))
      _ = (1+3*(k+1):ℕ)*ε := by push_cast; ring

theorem eventually_curvatureIteration_failure_budget :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, (K:ℝ) ≤ Real.sqrt (Real.log (n:ℝ)) →
      (3*(K+1):ℕ)*ENNReal.ofReal ((n:ℝ)^(-(20:ℝ))) ≤
        ENNReal.ofReal ((n:ℝ)^(-(19:ℝ))) := by
  filter_upwards [eventually_ge_atTop (36:ℕ)] with n hn K hK
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hN₃₆ : (36:ℝ) ≤ n := by exact_mod_cast hn
  have hLog : Real.log (n:ℝ) ≤ (n:ℝ) := (Real.log_le_sub_one_of_pos hN).trans (by linarith)
  have hRoot := Real.sqrt_le_sqrt hLog
  have hSq := Real.sq_sqrt hN.le
  have hRoot₀ := Real.sqrt_nonneg (n:ℝ)
  have hRoot₆ : 6 ≤ Real.sqrt (n:ℝ) := by nlinarith only [hN₃₆,hSq,hRoot₀]
  have hCount : 3*((K:ℝ)+1) ≤ (n:ℝ) := by
    have hK' := hK.trans hRoot
    nlinarith only [hK',hSq,hRoot₆]
  rw [← ENNReal.ofReal_natCast]
  push_cast
  rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤3*((K:ℝ)+1))]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hCount (Real.rpow_nonneg hN.le (-(20:ℝ)))
  have hPower : (n:ℝ)*(n:ℝ)^(-(20:ℝ)) = (n:ℝ)^(-(19:ℝ)) := by
    have h := Real.rpow_add hN 1 (-20)
    norm_num only [Real.rpow_one] at h
    norm_num at h ⊢
    exact h.symm
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,hPower] using h

theorem curvature_iteration_probability_of_step_estimates :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω], ∀ μ : Measure Ω,
      ∀ E P A C : ℕ → Set Ω, ∀ K : ℕ, (K:ℝ) ≤ Real.sqrt (Real.log (n:ℝ)) →
      (∀ k ≤ K, P k ⊆ E k) →
      μ (P 0)ᶜ ≤ ENNReal.ofReal ((n:ℝ)^(-(20:ℝ))) →
      (∀ k < K, P (k+1) = A (k+1) ∩ C (k+1)) →
      (∀ k < K, μ (E k \ A (k+1)) ≤ 2*ENNReal.ofReal ((n:ℝ)^(-(20:ℝ)))) →
      (∀ k < K, μ (A (k+1) \ C (k+1)) ≤ ENNReal.ofReal ((n:ℝ)^(-(20:ℝ)))) →
      μ (P K)ᶜ ≤ ENNReal.ofReal ((n:ℝ)^(-(19:ℝ))) := by
  filter_upwards [eventually_curvatureIteration_failure_budget] with n hn
  intro Ω _ μ E P A C K hK hSubset hBase hNext hA hC
  have h := measure_compl_curvatureIteration_le μ E P A C hSubset hBase hNext hA hC K le_rfl
  have hNat : (1+3*K:ℕ) ≤ 3*(K+1) := by omega
  have hCoefficient : ((1+3*K:ℕ):ℝ≥0∞) ≤ ((3*(K+1):ℕ):ℝ≥0∞) := by exact_mod_cast hNat
  exact h.trans ((mul_le_mul_left hCoefficient _).trans (hn K hK))

end

end AggarwalHuang
