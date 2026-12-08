import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dyadic bands of reciprocal square-root weights

Only occupied bands enter the finite block comparison. The geometric
series controls the band weights, and counting each coordinate in
its own band controls the weighted dimensions.
-/

namespace AggarwalHuang

open Filter
open scoped BigOperators Topology

noncomputable section

def dyadicBottomWeight (η : ℝ) (j : ℕ) : ℝ :=
  (Real.sqrt (η*(2:ℝ)^j))⁻¹

private theorem exists_dyadicBottomBand {η x : ℝ} (hη : 0 < η) (hx : η ≤ x) :
    ∃ j : ℕ, η*(2:ℝ)^j ≤ x ∧ x < η*(2:ℝ)^(j+1) := by
  have hT : Tendsto (fun j : ℕ => η*(2:ℝ)^j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop hη
  obtain ⟨j,hj⟩ := (hT.eventually (eventually_gt_atTop x)).exists
  have hE : ∃ j : ℕ, x < η*(2:ℝ)^(j+1) := by
    refine ⟨j,hj.trans_le ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hη.le
  refine ⟨Nat.find hE,?_,Nat.find_spec hE⟩
  cases hJ : Nat.find hE with
  | zero => simpa only [pow_zero,mul_one] using hx
  | succ j =>
    by_contra! h
    exact (Nat.find_min hE (by omega : j < Nat.find hE)) h

private theorem dyadicBottomWeight_sq {η : ℝ} (hη : 0 < η) (j : ℕ) :
    (dyadicBottomWeight η j)^2 = (η*(2:ℝ)^j)⁻¹ := by
  rw [dyadicBottomWeight,inv_pow,Real.sq_sqrt (by positivity)]

/-- The band decomposition produces the input weights for the
deterministic rectangular block bound. -/
theorem exists_dyadicBottomWeight_partition {ι : Type*} [Fintype ι]
    (x : ι → ℝ) {η : ℝ} (hη : 0 < η) (hx : ∀ i, 0 ≤ x i) :
    ∃ b : ι → ℕ,
      (∀ i, (Real.sqrt (η+x i))⁻¹ ≤ dyadicBottomWeight η (b i)) ∧
      (∑ j ∈ Finset.univ.image b, (dyadicBottomWeight η j)^2) ≤ 2/η ∧
      (∑ j ∈ Finset.univ.image b,
        (dyadicBottomWeight η j * Real.sqrt ((Finset.univ.filter (fun i => b i = j)).card : ℝ))^2) ≤
          2*∑ i, (η+x i)⁻¹ := by
  classical
  choose b hb using fun i => exists_dyadicBottomBand hη (le_add_of_nonneg_right (hx i))
  let J := Finset.univ.image b
  refine ⟨b,fun i => ?_,?_,?_⟩
  · exact inv_anti₀ (Real.sqrt_pos_of_pos (by positivity)) (Real.sqrt_le_sqrt (hb i).1)
  · simp_rw [dyadicBottomWeight_sq hη,mul_inv,← inv_pow]
    have hSum := ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹)
      (by norm_num : (2:ℝ)⁻¹<1)).mul_left η⁻¹).sum_le_tsum J (fun _ _ => by positivity)
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹)
      (by norm_num : (2:ℝ)⁻¹<1),show ((1:ℝ)-2⁻¹)⁻¹=2 by norm_num] at hSum
    simpa only [div_eq_mul_inv,mul_comm] using hSum
  · have hEach (i : ι) : (η*(2:ℝ)^(b i))⁻¹ ≤ 2*(η+x i)⁻¹ := by
      have h₁ : 0 < η+x i := add_pos_of_pos_of_nonneg hη (hx i)
      have h₂ : 0 < η*(2:ℝ)^(b i) := by positivity
      have hv := (hb i).2.le
      rw [pow_succ] at hv
      have h : η+x i ≤ (2:ℝ)*(η*(2:ℝ)^(b i)) := by linarith only [hv]
      rw [← one_div,← one_div,← mul_div_assoc,mul_one]
      exact (div_le_div_iff₀ h₂ h₁).mpr (by simpa only [one_mul] using h)
    have hCard (j : ℕ) :
        (dyadicBottomWeight η j * Real.sqrt ((Finset.univ.filter (fun i => b i = j)).card:ℝ))^2 =
          ∑ i ∈ Finset.univ.filter (fun i => b i=j), (η*(2:ℝ)^j)⁻¹ := by
      rw [mul_pow,dyadicBottomWeight_sq hη,Real.sq_sqrt (Nat.cast_nonneg _),
        Finset.sum_const,nsmul_eq_mul,mul_comm]
    simp_rw [hCard]
    have hF := Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset ι)) (t := J)
      (g := b) (fun i hi => Finset.mem_image_of_mem b hi) (fun j => (η*(2:ℝ)^j)⁻¹)
    rw [hF,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hEach i

end
end AggarwalHuang
