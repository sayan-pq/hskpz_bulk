import AggarwalHuang.DeformedDysonRegionDeterminant
import Mathlib.Data.Nat.Choose.Cast

/-!
# All factorial moments and void probabilities of a finite deformed Dyson region
-/

namespace AggarwalHuang

open Filter Set MeasureTheory Matrix Polynomial
open SixVertexJams.Dyson

noncomputable section

/-- The order-`k` integrated deformed Dyson correlation on `S^k`. -/
def dysonRegionCorrelationIntegral {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (S : Set ℝ) (k : ℕ) : ℝ :=
  ∫ y : Fin k → ℝ, (Matrix.of (fun i j : Fin k => dysonDeformedKernel t x (y i) (y j))).det
    ∂Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict S)

theorem dysonRegionCorrelationIntegral_eq_setIntegral {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (S : Set ℝ) (k : ℕ) :
    dysonRegionCorrelationIntegral t x S k =
      ∫ y : Fin k → ℝ in univ.pi (fun _ : Fin k => S),
        (Matrix.of (fun i j : Fin k => dysonDeformedKernel t x (y i) (y j))).det := by
  rw [dysonRegionCorrelationIntegral,volume_pi,Measure.restrict_pi_pi]

theorem sum_submatrixDet_eq_zero_of_rank_lt {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hk : n < k) :
    (∑ f : Fin k → Fin n, (M.submatrix f f).det) = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  have hN : ¬ Function.Injective f := by
    intro hf
    have hCard := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hCard
    exact hk.not_ge hCard
  simp only [Function.Injective] at hN
  push_neg at hN
  obtain ⟨i,j,hij,hne⟩ := hN
  exact Matrix.det_zero_of_row_eq hne (funext (fun _ => by simp only [Matrix.submatrix_apply,hij]))

theorem dysonRegionCorrelationIntegral_eq_zero_of_rank_lt {n k : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (S : Set ℝ) (hk : n < k) : dysonRegionCorrelationIntegral t x S k = 0 := by
  rw [dysonRegionCorrelationIntegral,integral_dysonDeformedRegionDet_eq_sum_submatrixDet ht x S,
    sum_submatrixDet_eq_zero_of_rank_lt _ hk]

theorem integrable_choose_dysonCountIn {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    Integrable (fun y => ((dysonCountIn S y).choose k : ℝ)) μ := by
  have hM : Measurable (fun y : Fin n → ℝ => ((dysonCountIn S y).choose k : ℝ)) :=
    (Measurable.of_discrete (f := fun a : ℕ => (a.choose k : ℝ))).comp (measurable_dysonCountIn hS)
  apply (integrable_const (n.choose k : ℝ)).mono' hM.aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.choose_le_choose k (by simpa using dysonCountIn_le_card S y)

theorem one_add_pow_dysonCountIn {n : ℕ} (S : Set ℝ) (v : ℝ) (y : Fin n → ℝ) :
    (1+v)^(dysonCountIn S y) =
      ∑ k ∈ Finset.range (n+1), v^k*((dysonCountIn S y).choose k : ℝ) := by
  let N := dysonCountIn S y
  have hN : N ≤ n := by simpa [N] using dysonCountIn_le_card S y
  change (1+v)^N = _
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
  intro k hk hk'
  rw [Finset.mem_range,not_lt] at hk'
  rw [Nat.choose_eq_zero_of_lt (show N < k by omega),Nat.cast_zero,mul_zero]

theorem integral_pow_dysonCountIn_eq_correlation_sum {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {S : Set ℝ} (hS : MeasurableSet S) (v : ℝ) :
    (∫ y, (1+v)^dysonCountIn S y ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      ∑ k ∈ Finset.range (n+1), v^k*(dysonRegionCorrelationIntegral t x.val S k/(k.factorial:ℝ)) := by
  rw [integral_pow_dysonCountIn_deformed ht x hS,det_one_add_smul_eq_tupleDeterminants,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro k _
  rw [dysonRegionCorrelationIntegral,integral_dysonDeformedRegionDet_eq_sum_submatrixDet ht x.val S]
  ring

/-- The expected binomial coefficient of the number of particles in any measurable region equals
its integrated factorial correlation divided by the factorial. This also holds for `k > n`. -/
theorem integral_choose_dysonCountIn_deformed {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    (∫ y, ((dysonCountIn S y).choose k : ℝ) ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      dysonRegionCorrelationIntegral t x.val S k/(k.factorial:ℝ) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  by_cases hk : k ≤ n
  · let a (j : ℕ) := ∫ y, ((dysonCountIn S y).choose j : ℝ) ∂μ
    let b (j : ℕ) := dysonRegionCorrelationIntegral t x.val S j/(j.factorial:ℝ)
    let P : Polynomial ℝ := ∑ j ∈ Finset.range (n+1), C (a j) * X^j
    let Q : Polynomial ℝ := ∑ j ∈ Finset.range (n+1), C (b j) * X^j
    have hPQ : P = Q := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.Ioi_infinite (-1 : ℝ)).mono ?_
      intro v _
      have hP : (∫ y, (1+v)^dysonCountIn S y ∂μ) = P.eval v := by
        simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
        simp_rw [one_add_pow_dysonCountIn S v]
        rw [integral_finsetSum _ (fun j _ => (integrable_choose_dysonCountIn μ hS j).const_mul _)]
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_const_mul,mul_comm]
      have hQ : (∫ y, (1+v)^dysonCountIn S y ∂μ) = Q.eval v := by
        rw [integral_pow_dysonCountIn_eq_correlation_sum ht x hS]
        simp only [Q,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,b]
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
      exact hP.symm.trans hQ
    have hCoeff (c : ℕ → ℝ) :
        (∑ j ∈ Finset.range (n+1), C (c j)*X^j).coeff k = c k := by
      rw [finsetSum_coeff,Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [coeff_X_pow,Ne.symm hj]
      · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
    exact (hCoeff a).symm.trans ((congrArg (fun p : Polynomial ℝ => p.coeff k) hPQ).trans (hCoeff b))
  · have hZ (y : Fin n → ℝ) : ((dysonCountIn S y).choose k : ℝ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt ((by simpa using dysonCountIn_le_card S y : dysonCountIn S y ≤ n).trans_lt
        (lt_of_not_ge hk)),Nat.cast_zero]
    simp_rw [hZ,integral_zero,dysonRegionCorrelationIntegral_eq_zero_of_rank_lt ht x.val S (lt_of_not_ge hk),zero_div]

/-- The probability of an empty region is the finite Fredholm series for the actual Dyson law. -/
theorem dysonMotionMeasure_void_eq_regionFredholm {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {S : Set ℝ} (hS : MeasurableSet S) :
    (dysonMotionMeasure t ⟨x.val,x.property.monotone⟩).real {y | dysonCountIn S y = 0} =
      ∑' k : ℕ, (-1:ℝ)^k*(dysonRegionCorrelationIntegral t x.val S k/(k.factorial:ℝ)) := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  let E := {y : Fin n → ℝ | dysonCountIn S y = 0}
  have hE : MeasurableSet E := measurableSet_eq_fun (measurable_dysonCountIn hS) measurable_const
  have he (y : Fin n → ℝ) : E.indicator (fun _ => (1:ℝ)) y = (1+(-1:ℝ))^dysonCountIn S y := by
    by_cases h : dysonCountIn S y = 0 <;> simp [E,h]
  calc
    μ.real E = ∫ y, E.indicator (fun _ => (1:ℝ)) y ∂μ := by
      rw [integral_indicator hE,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
    _ = ∫ y, (1+(-1:ℝ))^dysonCountIn S y ∂μ := integral_congr_ae (ae_of_all _ he)
    _ = _ := by
      rw [integral_pow_dysonCountIn_eq_correlation_sum ht x hS,
        tsum_eq_sum (s := Finset.range (n+1))]
      intro k hk
      rw [dysonRegionCorrelationIntegral_eq_zero_of_rank_lt ht x.val S (by
        rw [Finset.mem_range] at hk
        omega),zero_div,mul_zero]

end
end AggarwalHuang
