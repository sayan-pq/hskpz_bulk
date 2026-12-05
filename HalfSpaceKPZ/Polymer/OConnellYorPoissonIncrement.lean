module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonBridgeMass
import Mathlib.Data.Nat.Choose.Sum

/-! # A spatial increment bound for the Poisson transition kernel -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The Poisson transition mass, extended by zero to negative increments. -/
@[expose] def oyPoissonAtom (r : ℝ≥0) (j : ℤ) : ℝ :=
  if 0 ≤ j then (poissonMeasure r).real {j.toNat} else 0

@[simp] theorem oyPoissonAtom_natCast (r : ℝ≥0) (j : ℕ) :
    oyPoissonAtom r (j:ℤ) = (poissonMeasure r).real {j} := by
  simp [oyPoissonAtom]

theorem oyPoissonAtom_nonneg (r : ℝ≥0) (j : ℤ) : 0 ≤ oyPoissonAtom r j := by
  rw [oyPoissonAtom]; split <;> positivity

private theorem poissonAtom_succ_mul (r : ℝ≥0) (j : ℕ) :
    (poissonMeasure r).real {j+1}*((j:ℝ)+1) = (poissonMeasure r).real {j}*(r:ℝ) := by
  rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

private theorem poissonAtom_succ_ge (r : ℝ≥0) (j : ℕ) (h : (j:ℝ)+1 ≤ r) :
    (poissonMeasure r).real {j} ≤ (poissonMeasure r).real {j+1} := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (j:ℝ)+1)
  rw [poissonAtom_succ_mul]
  exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg

private theorem poissonAtom_succ_le (r : ℝ≥0) (j : ℕ) (h : (r:ℝ) ≤ (j:ℝ)+1) :
    (poissonMeasure r).real {j+1} ≤ (poissonMeasure r).real {j} := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (j:ℝ)+1)
  rw [poissonAtom_succ_mul]
  exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg

private theorem poissonAtom_sum_abs_sub_eq_of_le (r : ℝ≥0) (n : ℕ) (h : (n:ℝ) ≤ r) :
    (∑ j ∈ range (n+1), |oyPoissonAtom r (j:ℤ)-oyPoissonAtom r ((j:ℤ)-1)|) = oyPoissonAtom r (n:ℤ) := by
  induction n with
  | zero =>
    simp [oyPoissonAtom]
  | succ n ih =>
    have h' : (n:ℝ) ≤ r := le_trans (by linarith : (n:ℝ) ≤ (n:ℝ)+1) (by exact_mod_cast h)
    have hS : oyPoissonAtom r (n:ℤ) ≤ oyPoissonAtom r (↑(n+1):ℤ) := by
      simp only [oyPoissonAtom_natCast]
      exact poissonAtom_succ_ge r n (by exact_mod_cast h)
    rw [sum_range_succ,ih h']
    simp only [Nat.cast_succ,add_sub_cancel_right]
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hS)),add_sub_cancel]

theorem poissonAtom_sum_abs_sub_le (r : ℝ≥0) (M : ℝ)
    (hM : ∀ j : ℕ, (poissonMeasure r).real {j} ≤ M) (n : ℕ) :
    (∑ j ∈ range (n+1), |oyPoissonAtom r (j:ℤ)-oyPoissonAtom r ((j:ℤ)-1)|) ≤
      2*M-oyPoissonAtom r (n:ℤ) := by
  induction n with
  | zero =>
    rw [poissonAtom_sum_abs_sub_eq_of_le r 0 (by exact_mod_cast r.property),oyPoissonAtom_natCast]
    linarith [hM 0]
  | succ n ih =>
    by_cases h : ((n+1:ℕ):ℝ) ≤ r
    · rw [poissonAtom_sum_abs_sub_eq_of_le r _ h,oyPoissonAtom_natCast]
      linarith [hM (n+1)]
    · have hS : oyPoissonAtom r (↑(n+1):ℤ) ≤ oyPoissonAtom r (n:ℤ) := by
        simp only [oyPoissonAtom_natCast]
        exact poissonAtom_succ_le r n (by exact_mod_cast (lt_of_not_ge h).le)
      rw [sum_range_succ]
      simp only [Nat.cast_succ,add_sub_cancel_right]
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hS))]
      push_cast at hS
      linarith

theorem poissonAtom_add_eq_sum_range (r s : ℝ≥0) (n : ℕ) :
    oyPoissonAtom (r+s) (n:ℤ) = ∑ j ∈ range (n+1), oyPoissonAtom r ((n-j:ℕ):ℤ)*oyPoissonAtom s (j:ℤ) := by
  simp only [oyPoissonAtom_natCast,poissonMeasure_real_singleton,NNReal.coe_add,neg_add,Real.exp_add]
  rw [add_comm (r:ℝ) _,add_pow,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  have h : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hBin := Nat.choose_mul_factorial_mul_factorial h
  have hBin' : (n.choose j:ℝ)*(j.factorial:ℝ)*((n-j).factorial:ℝ) = n.factorial := by
    exact_mod_cast hBin
  rw [← hBin']
  have hF : (j.factorial:ℝ) ≠ 0 := by positivity
  have hF' : ((n-j).factorial:ℝ) ≠ 0 := by positivity
  have hC : (n.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  field_simp [hF,hF',hC]

private theorem poissonAtom_add_sub_eq_sum_range (r : ℝ≥0) (n : ℕ) :
    oyPoissonAtom (r+r) (n:ℤ)-oyPoissonAtom (r+r) ((n:ℤ)-1) =
      ∑ j ∈ range (n+1), oyPoissonAtom r ((n-j:ℕ):ℤ)*
        (oyPoissonAtom r (j:ℤ)-oyPoissonAtom r ((j:ℤ)-1)) := by
  rw [poissonAtom_add_eq_sum_range,show (∑ j ∈ range (n+1),
      oyPoissonAtom r ((n-j:ℕ):ℤ)*(oyPoissonAtom r (j:ℤ)-oyPoissonAtom r ((j:ℤ)-1))) =
      (∑ j ∈ range (n+1),oyPoissonAtom r ((n-j:ℕ):ℤ)*oyPoissonAtom r (j:ℤ))-
      (∑ j ∈ range (n+1),oyPoissonAtom r ((n-j:ℕ):ℤ)*oyPoissonAtom r ((j:ℤ)-1)) by
        simp_rw [mul_sub,sum_sub_distrib]]
  congr 1
  cases n with
  | zero => simp [oyPoissonAtom]
  | succ n =>
    rw [sum_range_succ',show ((n+1:ℕ):ℤ)-1 = (n:ℤ) by omega,poissonAtom_add_eq_sum_range]
    have hz : oyPoissonAtom r (-1) = 0 := by norm_num [oyPoissonAtom]
    simp only [Nat.cast_succ,add_sub_cancel_right,Nat.cast_zero,zero_sub,hz,mul_zero,add_zero]
    exact sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ_eq_sub]

/-- The adjacent-site difference of the Poisson transition kernel is bounded
by one universal constant times the inverse of its intensity. -/
theorem exists_oyPoissonAtom_sub_one_le_inv :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ≥0), 0 < r → ∀ j : ℤ,
      |oyPoissonAtom r j-oyPoissonAtom r (j-1)| ≤ C/(r:ℝ) := by
  obtain ⟨C,hC,hB⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  refine ⟨4*C^2,by positivity,fun r hr j ↦ ?_⟩
  by_cases h : 0 ≤ j
  · let q := r/2
    have hq : 0 < q := div_pos hr (by norm_num)
    let M := C/√(q:ℝ)
    have hM : ∀ n : ℕ, (poissonMeasure q).real {n} ≤ M := fun n ↦ hB q n hq
    have hQ : q+q = r := by simp [q]
    let n := j.toNat
    have hn : (n:ℤ) = j := Int.toNat_of_nonneg h
    rw [← hQ,← hn,poissonAtom_add_sub_eq_sum_range]
    have hV := poissonAtom_sum_abs_sub_le q M hM n
    calc
      _ ≤ ∑ a ∈ range (n+1), M*|oyPoissonAtom q (a:ℤ)-oyPoissonAtom q ((a:ℤ)-1)| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
        rw [abs_mul,abs_of_nonneg (oyPoissonAtom_nonneg q _),oyPoissonAtom_natCast]
        exact mul_le_mul_of_nonneg_right (hM (n-a)) (abs_nonneg _)
      _ ≤ M*(2*M) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hV.trans (sub_le_self _ (oyPoissonAtom_nonneg q _))) (by positivity)
      _ = _ := by
        dsimp only [M]
        rw [show C/√(q:ℝ)*(2*(C/√(q:ℝ))) = 2*C^2/(√(q:ℝ))^2 by ring,
          Real.sq_sqrt (by positivity),NNReal.coe_add]
        ring
  · have h' : ¬0 ≤ j-1 := by omega
    rw [oyPoissonAtom,oyPoissonAtom,ite_eq_right h,ite_eq_right h',sub_self,abs_zero]
    positivity

private theorem abs_sub_le_mul_of_int_increment {f : ℤ → ℝ} {C : ℝ}
    (h : ∀ j, |f j-f (j-1)| ≤ C) (i j : ℤ) :
    |f i-f j| ≤ C*|(i:ℝ)-(j:ℝ)| := by
  have hN (k : ℤ) (n : ℕ) : |f (k+n)-f k| ≤ C*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := h (k+(n:ℤ)+1)
      rw [add_sub_cancel_right] at hh
      rw [Nat.cast_succ,Nat.cast_succ,mul_add,mul_one,← add_assoc]
      calc
        _ = |(f (k+(n:ℤ)+1)-f (k+n))+(f (k+n)-f k)| := by rw [sub_add_sub_cancel]
        _ ≤ _ := (abs_add_le ..).trans (by linarith only [add_le_add hh ih])
  wlog hle : j ≤ i generalizing i j
  · simpa only [abs_sub_comm] using this j i (le_of_not_ge hle)
  let n := (i-j).toNat
  have he : j+(n:ℤ) = i := by omega
  have hn := hN j n
  rw [he] at hn
  have hnc : (n:ℝ) = (i:ℝ)-(j:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hle))
  rw [hnc] at hn
  simpa only [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hle))] using hn

/-- Differences over arbitrary integer displacements inherit the discrete gradient bound. -/
theorem exists_oyPoissonAtom_sub_le_inv :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ≥0), 0 < r → ∀ i j : ℤ,
      |oyPoissonAtom r i-oyPoissonAtom r j| ≤ C*|(i:ℝ)-(j:ℝ)|/(r:ℝ) := by
  obtain ⟨C,hC,h⟩ := exists_oyPoissonAtom_sub_one_le_inv
  exact ⟨C,hC,fun r hr i j ↦ by
    rw [mul_div_right_comm]
    exact abs_sub_le_mul_of_int_increment (h r hr) i j⟩

/-- A single constant controls the transition density at diffusive scale. -/
theorem exists_diffusivePoissonAtom_le_inv_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q : ℝ), 0 < N → 0 < q → ∀ j : ℤ,
      √N*oyPoissonAtom (N*q).toNNReal j ≤ C/√q := by
  obtain ⟨C,hC,hB⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  refine ⟨C,hC,fun N q hN hq j ↦ ?_⟩
  by_cases hj : 0 ≤ j
  · rw [← Int.toNat_of_nonneg hj,oyPoissonAtom_natCast]
    have hR : 0 < (N*q).toNNReal := Real.toNNReal_pos.mpr (mul_pos hN hq)
    have h := mul_le_mul_of_nonneg_left (hB (N*q).toNNReal (Int.toNat j) hR) (Real.sqrt_nonneg N)
    rw [Real.coe_toNNReal _ (mul_nonneg hN.le hq.le),Real.sqrt_mul hN.le] at h
    exact h.trans_eq (by field_simp [(Real.sqrt_pos.mpr hN).ne',(Real.sqrt_pos.mpr hq).ne'])
  · rw [oyPoissonAtom,ite_eq_right hj,mul_zero]
    positivity

/-- At positive times the rescaled Poisson transition has a half-Hölder bound
in its final grid point. The final time gap has exponent `-3/4`. -/
theorem exists_diffusivePoissonAtom_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q : ℝ), 0 < N → 0 < q → ∀ i j : ℤ,
      |√N*oyPoissonAtom (N*q).toNNReal i-√N*oyPoissonAtom (N*q).toNNReal j| ≤
        C*√(|(i:ℝ)-(j:ℝ)|/√N)*q^(-(3/4:ℝ)) := by
  obtain ⟨B,hB,hMax⟩ := exists_diffusivePoissonAtom_le_inv_sqrt
  obtain ⟨D,hD,hDiff⟩ := exists_oyPoissonAtom_sub_le_inv
  refine ⟨√(2*B*D),by positivity,fun N q hN hq i j ↦ ?_⟩
  let r := (N*q).toNNReal
  let U := |√N*oyPoissonAtom r i-√N*oyPoissonAtom r j|
  let d := |(i:ℝ)-(j:ℝ)|/√N
  have hd : 0 ≤ d := by positivity
  have h₁ : U ≤ 2*B/√q := by
    rw [show 2*B/√q = B/√q+B/√q by ring]
    unfold U
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (oyPoissonAtom_nonneg ..)),
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (oyPoissonAtom_nonneg ..))]
      exact add_le_add (hMax N q hN hq i) (hMax N q hN hq j))
  have h₂ : U ≤ D*d/q := by
    unfold U
    rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := mul_le_mul_of_nonneg_left (hDiff r (Real.toNNReal_pos.mpr (mul_pos hN hq)) i j)
      (Real.sqrt_nonneg N)
    have hr : (r:ℝ) = N*q := Real.coe_toNNReal _ (mul_nonneg hN.le hq.le)
    rw [hr] at h
    refine h.trans_eq ?_
    change √N*(D*|(i:ℝ)-(j:ℝ)|/(N*q)) = D*(|(i:ℝ)-(j:ℝ)|/√N)/q
    conv_lhs => rw [show N*q = (√N)^2*q by rw [Real.sq_sqrt hN.le]]
    field_simp [(Real.sqrt_pos.mpr hN).ne',hq.ne']
  change U ≤ √(2*B*D)*√d*q^(-(3/4:ℝ))
  calc
    U = √(U*U) := by rw [← pow_two,Real.sqrt_sq (abs_nonneg _)]
    _ ≤ √((2*B/√q)*(D*d/q)) := Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
    _ = _ := by
      rw [show (2*B/√q)*(D*d/q) = (2*B*D)*d*(√q*q)⁻¹ by ring,
        Real.sqrt_mul (mul_nonneg (by positivity) hd),Real.sqrt_mul (by positivity : 0 ≤ 2*B*D),
        Real.sqrt_eq_rpow (x := (√q*q)⁻¹),Real.sqrt_eq_rpow (x := q),← Real.rpow_add_one hq.ne',
        ← Real.rpow_neg hq.le,← Real.rpow_mul hq.le]
      norm_num

end HalfSpaceKPZ.Polymer
