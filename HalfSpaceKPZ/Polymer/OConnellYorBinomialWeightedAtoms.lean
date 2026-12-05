module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonHigherDifferences
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonLocalLimit

/-! # Uniform quadratic-weighted atoms for a Poisson bridge cut -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyPoissonAtom_prev_mul_rate (r : ℝ≥0) (n : ℤ) :
    (r:ℝ)*oyPoissonAtom r (n-1) = (n:ℝ)*oyPoissonAtom r n := by
  by_cases hn : 0 ≤ n
  · let k := n.toNat
    have hk : (k:ℤ) = n := Int.toNat_of_nonneg hn
    rw [← hk]
    cases k with
    | zero => simp [oyPoissonAtom]
    | succ k =>
      rw [show ((k.succ:ℕ):ℤ)-1 = (k:ℤ) by omega,oyPoissonAtom_natCast,oyPoissonAtom_natCast,Int.cast_natCast]
      simp only [poissonMeasure_real_singleton,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp
  · rw [oyPoissonAtom,ite_eq_right (show ¬(0:ℤ) ≤ n-1 by omega),oyPoissonAtom,ite_eq_right hn,mul_zero,mul_zero]

/-- Multiplication by the centered quadratic polynomial is a combination
of the second Poisson difference and one shifted atom. -/
theorem sq_sub_rate_mul_oyPoissonAtom_eq (r : ℝ≥0) (n : ℤ) :
    ((n:ℝ)-(r:ℝ))^2*oyPoissonAtom r n = (r:ℝ)^2*oyPoissonBackwardDifference r 2 n+
      (r:ℝ)*oyPoissonAtom r (n-1) := by
  have h₁ := oyPoissonAtom_prev_mul_rate r n
  have h₂ := oyPoissonAtom_prev_mul_rate r (n-1)
  have he : (r:ℝ)^2*oyPoissonAtom r (n-1-1) = ((n:ℝ)-1)*(n:ℝ)*oyPoissonAtom r n := by
    rw [pow_two,mul_assoc,h₂,Int.cast_sub,Int.cast_one,← mul_left_comm,h₁]
    ring
  simp only [oyPoissonBackwardDifference]
  have h₃ : (r:ℝ)^2*oyPoissonAtom r (n-1) = (r:ℝ)*(n:ℝ)*oyPoissonAtom r n := by
    rw [pow_two,mul_assoc,h₁,mul_assoc]
  nlinarith only [h₁,h₃,he]

/-- A Poisson atom weighted by its squared displacement is bounded by
one uniform constant times the square root of the intensity. -/
theorem exists_sq_sub_rate_mul_oyPoissonAtom_le_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ≥0), 0 < r → ∀ n : ℤ,
      ((n:ℝ)-(r:ℝ))^2*oyPoissonAtom r n ≤ C*√(r:ℝ) := by
  obtain ⟨C,hC,hM⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  obtain ⟨D,hD,hΔ⟩ := exists_oyPoissonBackwardDifference_le 2
  refine ⟨C+D,by positivity,fun r hr n ↦ ?_⟩
  have hR : 0 < √(r:ℝ) := sqrt_pos_of_pos hr
  have hB (j : ℤ) : oyPoissonAtom r j ≤ C/√(r:ℝ) := by
    by_cases hj : 0 ≤ j
    · rw [oyPoissonAtom,ite_eq_left hj]
      exact hM r j.toNat hr
    · rw [oyPoissonAtom,ite_eq_right hj]
      positivity
  rw [sq_sub_rate_mul_oyPoissonAtom_eq]
  calc
    _ ≤ (r:ℝ)^2*(D/(√(r:ℝ))^(2+1))+(r:ℝ)*(C/√(r:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hΔ r hr n)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (hB _) r.property)
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt (show 0 ≤ (r:ℝ) from r.property)]
      simp only [Real.sqrt_sq hR.le]
      field_simp [hR.ne']
      ring

/-- Binomial mass at a cut of a Poisson bridge, parametrized by the two
positive durations through their fraction `p`. -/
@[expose] noncomputable def oyBinomialCutAtom (k j : ℕ) (p : ℝ) : ℝ :=
  (k.choose j:ℝ)*p^j*(1-p)^(k-j)

theorem oyBinomialCutAtom_nonneg (k j : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ oyBinomialCutAtom k j p := by unfold oyBinomialCutAtom; have := hp.1; have := sub_nonneg.mpr hp.2; positivity

theorem oyBinomialCutAtom_eq_bridgeMass {k j : ℕ} (hj : j ≤ k) {u t : ℝ} (ht : t ≠ 0) :
    oyBinomialCutAtom k j (u/t) = oyBinomialBridgeMass j (k-j) u t := by
  rw [oyBinomialCutAtom,oyBinomialBridgeMass,Nat.add_sub_of_le hj,show 1-u/t = (t-u)/t by field_simp]

theorem sum_oyBinomialCutAtom (k : ℕ) (p : ℝ) :
    ∑ j ∈ range (k+1), oyBinomialCutAtom k j p = 1 := by
  simpa only [oyBinomialCutAtom,show p+(1-p)=1 by ring,one_pow,nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc]
    using (add_pow p (1-p) k).symm

/-- The exact local binomial atom bound is stable under a quadratic weight
in the normalized displacement. This remains uniform up to either endpoint. -/
theorem exists_oyBinomialCutAtom_quadratic_le_inv_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ}, 0 < k → ∀ {p : ℝ}, p ∈ Set.Ioo 0 1 → ∀ j : ℕ,
      oyBinomialCutAtom k j p*(1+((j:ℝ)-(k:ℝ)*p)^2/((k:ℝ)*p*(1-p))) ≤
        C/√((k:ℝ)*p*(1-p)) := by
  obtain ⟨A,hA,hM⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  obtain ⟨B,hB,hW⟩ := exists_sq_sub_rate_mul_oyPoissonAtom_le_sqrt
  let C := Real.exp 1*(A*A+2*A*B)
  refine ⟨C,by positivity,?_⟩
  intro k hk p hp j
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  let r₁ := (k:ℝ)*p
  let r₂ := (k:ℝ)*(1-p)
  let V := (k:ℝ)*p*(1-p)
  let d := (j:ℝ)-r₁
  have hr₁ : 0 < r₁ := mul_pos hK hp.1
  have hr₂ : 0 < r₂ := mul_pos hK (sub_pos.mpr hp.2)
  have hV : 0 < V := mul_pos hr₁ (sub_pos.mpr hp.2)
  by_cases hj : j ≤ k
  · let P₁ := (poissonMeasure r₁.toNNReal).real {j}
    let P₂ := (poissonMeasure r₂.toNNReal).real {k-j}
    let Z := (poissonMeasure (k:ℝ≥0)).real {k}
    have hBind : oyBinomialCutAtom k j p*Z = P₁*P₂ := by
      have h := oyBinomialBridgeMass_mul_poisson j (k-j) (N := (k:ℝ)) (q := p) (t := 1) hK hp.1 hp.2
      rw [Nat.add_sub_of_le hj,mul_one,Real.toNNReal_natCast] at h
      rw [← oyBinomialCutAtom_eq_bridgeMass hj (by norm_num : (1:ℝ) ≠ 0),div_one] at h
      exact h
    have hInv : 1 ≤ (Real.exp 1*√(k:ℝ))*Z := by
      have h := mul_le_mul_of_nonneg_left (exp_neg_one_le_sqrt_mul_poissonMeasure_central k hk) (Real.exp_pos 1).le
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,← mul_assoc] at h
      exact h
    have hB₁ : P₁ ≤ A/√r₁ := by
      have h := hM r₁.toNNReal j (Real.toNNReal_pos.mpr hr₁)
      rwa [Real.coe_toNNReal _ hr₁.le] at h
    have hB₂ : P₂ ≤ A/√r₂ := by
      have h := hM r₂.toNNReal (k-j) (Real.toNNReal_pos.mpr hr₂)
      rwa [Real.coe_toNNReal _ hr₂.le] at h
    have hw₁ : d^2*P₁ ≤ B*√r₁ := by
      have h := hW r₁.toNNReal (Real.toNNReal_pos.mpr hr₁) (j:ℤ)
      rwa [Real.coe_toNNReal _ hr₁.le,Int.cast_natCast,oyPoissonAtom_natCast] at h
    have hD : ((k-j:ℕ):ℝ)-r₂ = -d := by
      rw [Nat.cast_sub hj]
      unfold d r₁ r₂
      ring
    have hw₂ : d^2*P₂ ≤ B*√r₂ := by
      have h := hW r₂.toNNReal (Real.toNNReal_pos.mpr hr₂) ((k-j:ℕ):ℤ)
      rwa [Real.coe_toNNReal _ hr₂.le,Int.cast_natCast,oyPoissonAtom_natCast,hD,neg_sq] at h
    have hσ : r₁*r₂ = (k:ℝ)*V := by unfold r₁ r₂ V; ring
    have hS : √r₁*√r₂ = √(k:ℝ)*√V := by rw [← Real.sqrt_mul hr₁.le,hσ,Real.sqrt_mul hK.le]
    have hSv := (Real.sqrt_pos.mpr hV).ne'
    have hMain : (P₁*P₂)*(1+d^2/V) ≤ (A*A+2*A*B)/(√r₁*√r₂) := by
      have hprod : P₁*P₂ ≤ A*A/(√r₁*√r₂) := by
        rw [← div_mul_div_comm]
        exact mul_le_mul hB₁ hB₂ ENNReal.toReal_nonneg (by positivity)
      have hWeight : P₁*P₂*(d^2/V) ≤ (2*A*B)/(√r₁*√r₂) := by
        have hAlgebra (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huV : u ≤ 2*V) :
            (B*√u)*(A/√v)/V ≤ (2*A*B)/(√u*√v) := by
          have hU := (Real.sqrt_pos.mpr hu).ne'
          have hV' := (Real.sqrt_pos.mpr hv).ne'
          apply (le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv))).mpr
          rw [show (B*√u*(A/√v)/V)*(√u*√v) = (A*B)*(u/V) by
            field_simp [hU,hV',hV.ne']; nlinarith only [Real.sq_sqrt hu.le]]
          have hq : u/V ≤ (2:ℝ) := (div_le_iff₀ hV).mpr huV
          exact (mul_le_mul_of_nonneg_left hq (mul_nonneg hA.le hB.le)).trans_eq (by ring)
        rcases le_total r₁ r₂ with h₁ | h₂
        · have huV : r₁ ≤ 2*V := by
            have hp' : p ≤ 1/2 := by
              unfold r₁ r₂ at h₁
              have := le_of_mul_le_mul_left h₁ hK
              linarith
            calc
              r₁ = r₁*1 := (mul_one _).symm
              _ ≤ r₁*(2*(1-p)) := mul_le_mul_of_nonneg_left (by linarith) hr₁.le
              _ = 2*V := by unfold r₁ V; ring
          calc
            _ = (d^2*P₁)*P₂/V := by ring
            _ ≤ (B*√r₁)*(A/√r₂)/V := div_le_div_of_nonneg_right
              (mul_le_mul hw₁ hB₂ ENNReal.toReal_nonneg (by positivity)) hV.le
            _ ≤ _ := hAlgebra r₁ r₂ hr₁ hr₂ huV
        · have huV : r₂ ≤ 2*V := by
            have hp' : 1/2 ≤ p := by
              unfold r₁ r₂ at h₂
              have := le_of_mul_le_mul_left h₂ hK
              linarith
            calc
              r₂ = r₂*1 := (mul_one _).symm
              _ ≤ r₂*(2*p) := mul_le_mul_of_nonneg_left (by linarith) hr₂.le
              _ = 2*V := by unfold r₂ V; ring
          calc
            _ = (d^2*P₂)*P₁/V := by ring
            _ ≤ (B*√r₂)*(A/√r₁)/V := div_le_div_of_nonneg_right
              (mul_le_mul hw₂ hB₁ ENNReal.toReal_nonneg (by positivity)) hV.le
            _ ≤ _ := by simpa only [mul_comm (√r₂) (√r₁)] using hAlgebra r₂ r₁ hr₂ hr₁ huV
      rw [mul_add,mul_one]
      exact (add_le_add hprod hWeight).trans_eq (by ring)
    change oyBinomialCutAtom k j p*(1+d^2/V) ≤ C/√V
    calc
      _ ≤ (oyBinomialCutAtom k j p*(1+d^2/V))*((Real.exp 1*√(k:ℝ))*Z) :=
        le_mul_of_one_le_right (mul_nonneg (oyBinomialCutAtom_nonneg k j ⟨hp.1.le,hp.2.le⟩) (by positivity)) hInv
      _ = (Real.exp 1*√(k:ℝ))*((P₁*P₂)*(1+d^2/V)) := by rw [← hBind]; ring
      _ ≤ (Real.exp 1*√(k:ℝ))*((A*A+2*A*B)/(√r₁*√r₂)) :=
        mul_le_mul_of_nonneg_left hMain (by positivity)
      _ = _ := by rw [hS]; unfold C; field_simp [(Real.sqrt_pos.mpr hK).ne',hSv]
  · rw [oyBinomialCutAtom,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj),Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    change 0 ≤ C/√V
    unfold C
    positivity

/-- Advancing the atom by one level changes its mass by the Poisson
factorial ratio. -/
theorem rate_mul_poissonMeasure_real_singleton_eq_succ (r : ℝ≥0) (n : ℕ) :
    (r:ℝ)*(poissonMeasure r).real {n} = ((n:ℝ)+1)*(poissonMeasure r).real {n+1} := by
  have h := oyPoissonAtom_prev_mul_rate r (((n+1:ℕ):ℤ))
  rw [show (((n+1:ℕ):ℤ))-1 = (n:ℤ) by omega,oyPoissonAtom_natCast,
    oyPoissonAtom_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_one] at h
  exact h

private theorem succ_mul_oyBinomialCutAtom_succ (k j : ℕ) (p : ℝ) :
    ((j:ℝ)+1)*oyBinomialCutAtom (k+1) (j+1) p = ((k:ℝ)+1)*p*oyBinomialCutAtom k j p := by
  have hChoose : ((j:ℝ)+1)*((k+1).choose (j+1):ℝ) = ((k:ℝ)+1)*(k.choose j:ℝ) := by
    rw [mul_comm ((j:ℝ)+1)]
    exact_mod_cast (Nat.add_one_mul_choose_eq k j).symm
  unfold oyBinomialCutAtom
  rw [Nat.add_sub_add_right,pow_succ,← mul_assoc,← mul_assoc,hChoose]
  ring

private theorem sum_mul_oyBinomialCutAtom (k : ℕ) (p : ℝ) :
    ∑ j ∈ range (k+1), (j:ℝ)*oyBinomialCutAtom k j p = (k:ℝ)*p := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero]
    simp_rw [succ_mul_oyBinomialCutAtom_succ]
    rw [← mul_sum,sum_oyBinomialCutAtom,mul_one]

private theorem sum_mul_sub_one_mul_oyBinomialCutAtom (k : ℕ) (p : ℝ) :
    ∑ j ∈ range (k+1), (j:ℝ)*((j:ℝ)-1)*oyBinomialCutAtom k j p = (k:ℝ)*((k:ℝ)-1)*p^2 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero,add_sub_cancel_right]
    have h (j : ℕ) : ((j:ℝ)+1)*(j:ℝ)*oyBinomialCutAtom (k+1) (j+1) p =
        (((k:ℝ)+1)*p)*((j:ℝ)*oyBinomialCutAtom k j p) := by
      rw [show ((j:ℝ)+1)*(j:ℝ)*oyBinomialCutAtom (k+1) (j+1) p =
        (j:ℝ)*(((j:ℝ)+1)*oyBinomialCutAtom (k+1) (j+1) p) by ring,
        succ_mul_oyBinomialCutAtom_succ]
      ring
    simp_rw [h]
    rw [← mul_sum,sum_mul_oyBinomialCutAtom]
    ring

/-- The exact sum needed for the one-site marginal of the rank-two
consecutive bridge is the binomial variance plus a squared displacement. -/
theorem sum_sq_sub_mul_oyBinomialCutAtom (k : ℕ) (p a : ℝ) :
    ∑ j ∈ range (k+1), ((j:ℝ)-a)^2*oyBinomialCutAtom k j p =
      (a-(k:ℝ)*p)^2+(k:ℝ)*p*(1-p) := by
  have h (j : ℕ) : ((j:ℝ)-a)^2*oyBinomialCutAtom k j p =
      (j:ℝ)*((j:ℝ)-1)*oyBinomialCutAtom k j p+
        (1-2*a)*((j:ℝ)*oyBinomialCutAtom k j p)+a^2*oyBinomialCutAtom k j p := by ring
  simp_rw [h,sum_add_distrib,← mul_sum,sum_mul_sub_one_mul_oyBinomialCutAtom,
    sum_mul_oyBinomialCutAtom,sum_oyBinomialCutAtom]
  ring

end HalfSpaceKPZ.Polymer
