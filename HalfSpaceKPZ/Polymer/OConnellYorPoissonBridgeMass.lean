module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-! # Uniform atom estimates for the Poisson bridge count law -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem poisson_numerator_le_stirling_numerator {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hn : 0 < n) : exp (-r)*r^n ≤ ((n:ℝ)/exp 1)^n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hN := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr hn')) hn'.le
  rw [log_div hr.ne' hn'.ne'] at hN
  have hEq : (n:ℝ)*(r/n-1) = r-n := by field_simp
  rw [hEq] at hN
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (exp_pos _).ne' (pow_ne_zero _ hr.ne'),log_exp,log_pow,log_pow,
    log_div hn'.ne' (exp_pos _).ne',log_exp]
  linarith

private theorem poissonMeasure_real_singleton_le_of_rate_le_twice_count {r : ℝ≥0}
    (hr : 0 < r) {n : ℕ} (h : (r:ℝ) ≤ 2*(n:ℝ)) :
    √(r:ℝ)*(poissonMeasure r).real {n} ≤ 1 := by
  have hn : 0 < n := by
    have hr' : 0 < (r:ℝ) := hr
    by_contra! he
    interval_cases n
    norm_num at h
    exact hr'.not_ge h
  have hp := poisson_numerator_le_stirling_numerator (show 0 < (r:ℝ) from hr) hn
  have hS : √(r:ℝ) ≤ √(2*π*(n:ℝ)) := by
    apply sqrt_le_sqrt
    exact h.trans (by nlinarith [Real.two_le_pi, Nat.cast_nonneg (α := ℝ) n])
  rw [poissonMeasure_real_singleton,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact (mul_le_mul hS hp (by positivity) (by positivity)).trans (Stirling.le_factorial_stirling n)

private theorem sqrt_mul_exp_neg_le_one (x : ℝ) (hx : 0 ≤ x) : √x*exp (-x) ≤ 1 := by
  rw [exp_neg,← div_eq_mul_inv]
  apply (div_le_one (exp_pos _)).mpr
  refine le_trans ?_ (Real.add_one_le_exp x)
  nlinarith [Real.sq_sqrt hx, sq_nonneg (√x-1/2)]

/-- Every atom of a Poisson law with positive rate is at most
a universal constant times the inverse square root of its rate. -/
theorem exists_poissonMeasure_real_singleton_le_inv_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ≥0) (n : ℕ), 0 < r →
      (poissonMeasure r).real {n} ≤ C/√(r:ℝ) := by
  let c := (1-log 2)/2
  have hc : 0 < c := by
    unfold c
    have h := log_lt_sub_one_of_pos (show 0 < (2:ℝ) by norm_num) (by norm_num)
    linarith
  let C := max 1 (√c)⁻¹
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun r n hr ↦ ?_⟩
  have hr' : 0 < (r:ℝ) := hr
  have hS : 0 < √(r:ℝ) := sqrt_pos_of_pos hr'
  apply (le_div_iff₀ hS).mpr
  rw [mul_comm]
  by_cases hn : (r:ℝ) ≤ 2*(n:ℝ)
  · exact (poissonMeasure_real_singleton_le_of_rate_le_twice_count hr hn).trans (le_max_left _ _)
  · let q : ℝ≥0 := r/2
    have he₁ : (r:ℝ) = (q:ℝ)*2 := by simp [q]
    have hp : (poissonMeasure r).real {n} =
        exp (-(r:ℝ)/2)*(2:ℝ)^n*(poissonMeasure q).real {n} := by
      rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton,he₁, mul_pow]
      have he : -((q:ℝ)*2)/2 = -(q:ℝ) := by ring
      rw [he]
      have hExp : exp (-((q:ℝ)*2)) = exp (-(q:ℝ))*exp (-(q:ℝ)) := by
        rw [← exp_add]
        congr 1
        ring
      rw [hExp]
      ring
    have hPow : (2:ℝ)^n ≤ exp ((r:ℝ)/2*log 2) := by
      calc
        (2:ℝ)^n = exp ((n:ℝ)*log 2) := by rw [exp_natCast_mul,exp_log (by norm_num : 0 < (2:ℝ))]
        _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (log_nonneg (by norm_num)))
    have hP : (poissonMeasure r).real {n} ≤ exp (-c*(r:ℝ)) := by
      calc
        _ ≤ exp (-(r:ℝ)/2)*(2:ℝ)^n := by
          rw [hp]
          exact mul_le_of_le_one_right (by positivity) measureReal_le_one
        _ ≤ exp (-(r:ℝ)/2)*exp ((r:ℝ)/2*log 2) := mul_le_mul_of_nonneg_left hPow (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; unfold c; ring
    have hX := sqrt_mul_exp_neg_le_one (c*(r:ℝ)) (mul_nonneg hc.le hr'.le)
    rw [sqrt_mul hc.le,mul_assoc] at hX
    have hB : √(r:ℝ)*exp (-c*(r:ℝ)) ≤ (√c)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (sqrt_pos_of_pos hc)).mpr
      rw [mul_comm]
      simpa only [neg_mul] using hX
    exact ((mul_le_mul_of_nonneg_left hP hS.le).trans hB).trans (le_max_right _ _)

/-- A central Poisson atom is bounded below at the same square-root scale. -/
theorem exp_neg_one_le_sqrt_mul_poissonMeasure_central (k : ℕ) (hk : 0 < k) :
    exp (-1) ≤ √(k:ℝ)*(poissonMeasure (k:ℝ≥0)).real {k} := by
  have h₀ : Stirling.stirlingSeq k ≤ exp 1/√(2:ℝ) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simpa only [Function.comp_apply,show Nat.succ 0 = 1 from rfl,Stirling.stirlingSeq_one] using
      (Stirling.stirlingSeq'_antitone (Nat.zero_le m))
  have hDen : 0 < √(2*(k:ℝ))*((k:ℝ)/exp 1)^k := by positivity
  have hF := (div_le_iff₀ hDen).mp (show
    (k.factorial:ℝ)/(√(2*(k:ℝ))*((k:ℝ)/exp 1)^k) ≤ exp 1/√(2:ℝ) from h₀)
  have hE : ((k:ℝ)/exp 1)^k = exp (-(k:ℝ))*(k:ℝ)^k := by
    rw [div_pow,← exp_natCast_mul,mul_one,div_eq_mul_inv,exp_neg,mul_comm]
  rw [sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),hE] at hF
  have hFF : (k.factorial:ℝ) ≤ exp 1*√(k:ℝ)*(exp (-(k:ℝ))*(k:ℝ)^k) := by
    convert hF using 1
    field_simp
  rw [poissonMeasure_real_singleton,NNReal.coe_natCast,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left hFF (exp_pos _).le).trans_eq ?_
  rw [mul_assoc (exp 1),← mul_assoc (exp (-1)),← exp_add,neg_add_cancel,exp_zero,one_mul]

/-- Multinomial mass on the grid of bridge increments with total count k. -/
@[expose] def oyPoissonBridgeCountMass {ι : Type*} [Fintype ι]
    (k : ℕ) (r : ι → ℝ≥0) (a : ι → ℕ) : ℝ :=
  (k.factorial:ℝ)*∏ j, (r j:ℝ)^(a j)/(a j).factorial

/-- Poissonizing a bridge count vector at any total intensity. -/
theorem oyPoissonBridgeCountMass_mul_poisson {ι : Type*} [Fintype ι]
    {k : ℕ} (rate : ℝ≥0) (r : ι → ℝ≥0) (a : ι → ℕ)
    (hr : ∑ j, r j = 1) (ha : ∑ j, a j = k) :
    oyPoissonBridgeCountMass k r a*(poissonMeasure rate).real {k} =
      ∏ j, (poissonMeasure (rate*r j)).real {a j} := by
  have hF : (k.factorial:ℝ) ≠ 0 := by positivity
  have hE : (∑ j, -(rate:ℝ)*(r j:ℝ)) = -(rate:ℝ) := by
    rw [← Finset.mul_sum]
    simp only [← NNReal.coe_sum,hr,NNReal.coe_one,mul_one]
  have hDiag (j : ι) : (poissonMeasure (rate*r j)).real {a j} =
      exp (-(rate:ℝ)*(r j:ℝ))*((rate:ℝ)^a j*((r j:ℝ)^a j/(a j).factorial)) := by
    rw [poissonMeasure_real_singleton]
    simp only [NNReal.coe_mul,neg_mul,mul_pow,mul_div_assoc]
  simp_rw [hDiag]
  rw [Finset.prod_mul_distrib,← Real.exp_sum,hE,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,ha,poissonMeasure_real_singleton]
  unfold oyPoissonBridgeCountMass
  field_simp [hF]

/-- At the central total intensity, Poissonization cancels the radius and
exponential weights exactly. -/
theorem oyPoissonBridgeCountMass_mul_central {ι : Type*} [Fintype ι]
    {k : ℕ} (r : ι → ℝ≥0) (a : ι → ℕ)
    (hr : ∑ j, r j = 1) (ha : ∑ j, a j = k) :
    oyPoissonBridgeCountMass k r a*(poissonMeasure (k:ℝ≥0)).real {k} =
      ∏ j, (poissonMeasure ((k:ℝ≥0)*r j)).real {a j} :=
  oyPoissonBridgeCountMass_mul_poisson (k:ℝ≥0) r a hr ha

/-- The bridge mass is bounded by the product of reciprocal square-root
increment intensities times the single central normalization. -/
theorem exists_oyPoissonBridgeCountMass_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {k : ℕ}, 0 < k → ∀ (r : ι → ℝ≥0) (a : ι → ℕ),
      (∀ j, 0 < r j) → (∑ j, r j = 1) → (∑ j, a j = k) →
      oyPoissonBridgeCountMass k r a ≤
        (exp 1*√(k:ℝ))*∏ j, C/√((k:ℝ)*(r j:ℝ)) := by
  obtain ⟨C,hC,hP⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  refine ⟨C,hC,?_⟩
  intro ι hFin k hk r a hrPos hr ha
  let D := exp 1*√(k:ℝ)
  let U := ∏ j, C/√((k:ℝ)*(r j:ℝ))
  let p := (poissonMeasure (k:ℝ≥0)).real {k}
  have hLower : 1 ≤ D*p := by
    have h := mul_le_mul_of_nonneg_left (exp_neg_one_le_sqrt_mul_poissonMeasure_central k hk) (exp_pos 1).le
    have hOne : exp 1 * exp (-1) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    rw [hOne,← mul_assoc] at h
    exact h
  have hProduct : oyPoissonBridgeCountMass k r a*p ≤ U := by
    rw [oyPoissonBridgeCountMass_mul_central r a hr ha]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg)
    intro j _
    simpa only [NNReal.coe_mul,NNReal.coe_natCast,Measure.real] using
      hP ((k:ℝ≥0)*r j) (a j) (mul_pos (Nat.cast_pos.mpr hk) (hrPos j))
  calc
    oyPoissonBridgeCountMass k r a ≤ (oyPoissonBridgeCountMass k r a)*(D*p) :=
      le_mul_of_one_le_right (by unfold oyPoissonBridgeCountMass; positivity) hLower
    _ = D*(oyPoissonBridgeCountMass k r a*p) := by ring
    _ ≤ D*U := mul_le_mul_of_nonneg_left hProduct (by unfold D; positivity)

/-- The bridge count atoms sum to one over all count vectors with the
specified total. -/
theorem sum_oyPoissonBridgeCountMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (r : ι → ℝ≥0) (hr : ∑ j, r j = 1) :
    ∑ a ∈ Finset.piAntidiag Finset.univ k, oyPoissonBridgeCountMass k r a = 1 := by
  have hR : (∑ j, (r j:ℝ)) = 1 := by exact_mod_cast hr
  calc
    _ = ∑ a ∈ Finset.piAntidiag Finset.univ k,
        (Nat.multinomial Finset.univ a:ℝ)*∏ j, (r j:ℝ)^(a j) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hA : ∑ j, a j = k := (Finset.mem_piAntidiag.mp ha).1
      have hM := Nat.multinomial_spec Finset.univ a
      rw [hA] at hM
      have hMR : (∏ j, ((a j).factorial:ℝ))*(Nat.multinomial Finset.univ a:ℝ) =
          (k.factorial:ℝ) := by exact_mod_cast hM
      unfold oyPoissonBridgeCountMass
      rw [Finset.prod_div_distrib,← hMR]
      have hP : (∏ j, ((a j).factorial:ℝ)) ≠ 0 :=
        (Finset.prod_pos (fun _ _ ↦ by positivity)).ne'
      field_simp [hP]
    _ = (∑ j, (r j:ℝ))^k := (Finset.sum_pow_eq_sum_piAntidiag _ _ _).symm
    _ = 1 := by rw [hR,one_pow]

end HalfSpaceKPZ.Polymer
