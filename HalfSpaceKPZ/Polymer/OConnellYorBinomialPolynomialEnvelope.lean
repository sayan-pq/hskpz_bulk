module

public import HalfSpaceKPZ.Polymer.OConnellYorBinomialWeightedAtoms

/-! # Uniform local binomial bounds with arbitrary centered polynomial weights -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem poissonMeasure_real_singleton_exp_tilt (r : ℝ≥0) (s : ℝ) (n : ℕ) :
    Real.exp (s*((n:ℝ)-(r:ℝ)))*(poissonMeasure r).real {n} =
      Real.exp ((r:ℝ)*(Real.exp s-1-s))*(poissonMeasure ((r:ℝ)*Real.exp s).toNNReal).real {n} := by
  simp only [poissonMeasure_real_singleton]
  rw [Real.coe_toNNReal _ (mul_nonneg (show (0:ℝ) ≤ (r:ℝ) from r.property) (Real.exp_pos s).le)]
  rw [mul_pow,← exp_natCast_mul]
  have he : Real.exp ((r:ℝ)*(Real.exp s-1-s))*Real.exp (-((r:ℝ)*Real.exp s))*Real.exp ((n:ℝ)*s) =
      Real.exp (s*((n:ℝ)-(r:ℝ)))*Real.exp (-(r:ℝ)) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (s*((n:ℝ)-(r:ℝ)))*Real.exp (-(r:ℝ)))*((r:ℝ)^n/(n.factorial:ℝ)) := by ring
    _ = _ := by rw [← he]; ring

/-- At rates at least one, a Poisson atom has an exponential spatial envelope
at the diffusive scale, uniformly throughout its support. -/
theorem exists_exp_abs_center_mul_poissonMeasure_real_singleton_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ≥0), 1 ≤ r → ∀ n : ℕ,
      Real.exp (|(n:ℝ)-(r:ℝ)|/√(r:ℝ))*(poissonMeasure r).real {n} ≤ C/√(r:ℝ) := by
  obtain ⟨A,hA,hP⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  refine ⟨Real.exp 1*(A*Real.exp 1),by positivity,?_⟩
  intro r hr n
  have hr₁ : (1:ℝ) ≤ (r:ℝ) := hr
  have hr₀ : 0 < (r:ℝ) := zero_lt_one.trans_le hr₁
  have hR : 0 < √(r:ℝ) := Real.sqrt_pos.mpr hr₀
  have hR₁ : 1 ≤ √(r:ℝ) := Real.one_le_sqrt.mpr hr₁
  let d := (n:ℝ)-(r:ℝ)
  let s := if 0 ≤ d then 1/√(r:ℝ) else -(1/√(r:ℝ))
  have hSign : |d|/√(r:ℝ) = s*d := by
    unfold s
    split
    · rw [abs_of_nonneg (by assumption)]
      ring
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]
      ring
  have hs : |s| = 1/√(r:ℝ) := by
    unfold s
    split
    · rw [abs_of_nonneg (one_div_nonneg.mpr hR.le)]
    · rw [abs_neg,abs_of_nonneg (one_div_nonneg.mpr hR.le)]
  have hs₁ : |s| ≤ 1 := by rw [hs,div_le_one hR]; exact hR₁
  have hs₀ : -1 ≤ s := (abs_le.mp hs₁).1
  have hT : (r:ℝ)*(Real.exp s-1-s) ≤ 1 := by
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hs₁)
    rw [← sq_abs s,hs,div_pow,one_pow,Real.sq_sqrt (show (0:ℝ) ≤ (r:ℝ) from r.property)] at h
    have h' : (r:ℝ)*(Real.exp s-1-s) ≤ (r:ℝ)*(1/(r:ℝ)) := mul_le_mul_of_nonneg_left h hr₀.le
    exact h'.trans_eq (by rw [← mul_div_assoc,mul_one]; exact div_self hr₀.ne')
  let R := ((r:ℝ)*Real.exp s).toNNReal
  have hR' : 0 < R := Real.toNNReal_pos.mpr (mul_pos hr₀ (Real.exp_pos _))
  have hRcast : (R:ℝ) = (r:ℝ)*Real.exp s := Real.coe_toNNReal _ (mul_nonneg r.property (Real.exp_pos _).le)
  have hExp : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.mpr hs₀
  have hExpSq : (Real.exp (-1))^2 ≤ Real.exp (-1) := by
    rw [pow_two]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
  have hRootExp : √(Real.exp s) ≥ Real.exp (-1) :=
    (Real.le_sqrt_of_sq_le hExpSq).trans (Real.sqrt_le_sqrt hExp)
  have hRootR : √(r:ℝ)*Real.exp (-1) ≤ √(R:ℝ) := by
    rw [hRcast,Real.sqrt_mul (show 0 ≤ (r:ℝ) from r.property)]
    exact mul_le_mul_of_nonneg_left hRootExp hR.le
  change Real.exp (|d|/√(r:ℝ))*_ ≤ _
  rw [hSign,show d = (n:ℝ)-(r:ℝ) from rfl,poissonMeasure_real_singleton_exp_tilt]
  calc
    _ ≤ Real.exp 1*(A/√(R:ℝ)) :=
      mul_le_mul (Real.exp_le_exp.mpr hT) (hP R n hR') ENNReal.toReal_nonneg (Real.exp_pos _).le
    _ ≤ Real.exp 1*(A/(√(r:ℝ)*Real.exp (-1))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hA.le (by positivity) hRootR) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_neg]; field_simp [hR.ne',(Real.exp_pos (1:ℝ)).ne']

/-- When the binomial variance is at least one, the local atom has a
uniform exponential envelope in the displacement divided by its diffusive scale. -/
theorem exists_oyBinomialCutAtom_exp_le_inv_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} {p : ℝ}, p ∈ Set.Ioo 0 1 → 1 ≤ (k:ℝ)*p*(1-p) → ∀ j : ℕ,
      oyBinomialCutAtom k j p*Real.exp (|(j:ℝ)-(k:ℝ)*p|/√(2*((k:ℝ)*p*(1-p)))) ≤
        C/√((k:ℝ)*p*(1-p)) := by
  obtain ⟨A,hA,hP⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  obtain ⟨B,hB,hE⟩ := exists_exp_abs_center_mul_poissonMeasure_real_singleton_le
  refine ⟨Real.exp 1*(A*B),by positivity,?_⟩
  intro k p hp hV j
  let V := (k:ℝ)*p*(1-p)
  let r := (k:ℝ)*p
  let s := (k:ℝ)*(1-p)
  let d := (j:ℝ)-r
  let e := Real.exp (|d|/√(2*V))
  have hK : 0 < (k:ℝ) := by
    by_contra! h
    have h₀ : (k:ℝ)*p*(1-p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h hp.1.le) (sub_nonneg.mpr hp.2.le)
    linarith
  have hr : 0 < r := mul_pos hK hp.1
  have hs : 0 < s := mul_pos hK (sub_pos.mpr hp.2)
  have hV₀ : 0 < V := zero_lt_one.trans_le hV
  have hVr : V ≤ r := mul_le_of_le_one_right hr.le (by linarith [hp.1])
  have hVs : V ≤ s := by
    rw [show V = s*p by unfold s V; ring]
    exact mul_le_of_le_one_right hs.le hp.2.le
  by_cases hj : j ≤ k
  · let A₁ := (poissonMeasure r.toNNReal).real {j}
    let A₂ := (poissonMeasure s.toNNReal).real {k-j}
    let Z := (poissonMeasure (k:ℝ≥0)).real {k}
    have hBin : oyBinomialCutAtom k j p*Z = A₁*A₂ := by
      have h := oyBinomialBridgeMass_mul_poisson j (k-j) (N := (k:ℝ)) (q := p) (t := 1) hK hp.1 hp.2
      rw [Nat.add_sub_of_le hj,mul_one,Real.toNNReal_natCast,← oyBinomialCutAtom_eq_bridgeMass hj (by norm_num : (1:ℝ) ≠ 0),div_one] at h
      exact h
    have hZ : 1 ≤ (Real.exp 1*√(k:ℝ))*Z := by
      have h := mul_le_mul_of_nonneg_left (exp_neg_one_le_sqrt_mul_poissonMeasure_central k (Nat.cast_pos.mp hK))
        (Real.exp_pos 1).le
      rwa [← Real.exp_add,add_neg_cancel,Real.exp_zero,← mul_assoc] at h
    have hA₁ : A₁ ≤ A/√r := by
      have h := hP r.toNNReal j (Real.toNNReal_pos.mpr hr)
      rwa [Real.coe_toNNReal _ hr.le] at h
    have hA₂ : A₂ ≤ A/√s := by
      have h := hP s.toNNReal (k-j) (Real.toNNReal_pos.mpr hs)
      rwa [Real.coe_toNNReal _ hs.le] at h
    have hExp (v : ℝ) (hv : 0 < v) (hvV : v ≤ 2*V) : e ≤ Real.exp (|d|/√v) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hv) (Real.sqrt_le_sqrt hvV))
    have h₂ : ((k-j:ℕ):ℝ)-s = -d := by rw [Nat.cast_sub hj]; dsimp only [s,r,d]; ring
    have hProduct : (A₁*A₂)*e ≤ (A*B)/(√r*√s) := by
      rcases le_total r s with hrs | hsr
      · have hrV : r ≤ 2*V := by
          have h' : p ≤ 1/2 := by unfold r s at hrs; linarith [le_of_mul_le_mul_left hrs hK]
          calc
            r = r*1 := (mul_one _).symm
            _ ≤ r*(2*(1-p)) := mul_le_mul_of_nonneg_left (by linarith) hr.le
            _ = 2*V := by unfold r V; ring
        have hE₁ : e*A₁ ≤ B/√r := by
          have h := hE r.toNNReal (show 1 ≤ r.toNNReal from by
            exact_mod_cast (show (1:ℝ) ≤ (r.toNNReal:ℝ) by rw [Real.coe_toNNReal _ hr.le]; exact hV.trans hVr)) j
          rw [Real.coe_toNNReal _ hr.le] at h
          exact (mul_le_mul_of_nonneg_right (hExp r hr hrV) ENNReal.toReal_nonneg).trans h
        calc
          _ = (e*A₁)*A₂ := by ring
          _ ≤ (B/√r)*(A/√s) := mul_le_mul hE₁ hA₂ ENNReal.toReal_nonneg (by positivity)
          _ = _ := by ring
      · have hsV : s ≤ 2*V := by
          have h' : 1/2 ≤ p := by unfold r s at hsr; linarith [le_of_mul_le_mul_left hsr hK]
          calc
            s = s*1 := (mul_one _).symm
            _ ≤ s*(2*p) := mul_le_mul_of_nonneg_left (by linarith) hs.le
            _ = 2*V := by unfold s V; ring
        have hE₂ : e*A₂ ≤ B/√s := by
          have h := hE s.toNNReal (show 1 ≤ s.toNNReal from by
            exact_mod_cast (show (1:ℝ) ≤ (s.toNNReal:ℝ) by rw [Real.coe_toNNReal _ hs.le]; exact hV.trans hVs)) (k-j)
          rw [Real.coe_toNNReal _ hs.le,h₂,abs_neg] at h
          exact (mul_le_mul_of_nonneg_right (hExp s hs hsV) ENNReal.toReal_nonneg).trans h
        calc
          _ = A₁*(e*A₂) := by ring
          _ ≤ (A/√r)*(B/√s) := mul_le_mul hA₁ hE₂ (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) (by positivity)
          _ = _ := by ring
    have hS : √r*√s = √(k:ℝ)*√V := by
      rw [← Real.sqrt_mul hr.le,show r*s = (k:ℝ)*V by unfold r s V; ring,Real.sqrt_mul hK.le]
    change oyBinomialCutAtom k j p*e ≤ _
    calc
      _ ≤ (oyBinomialCutAtom k j p*e)*((Real.exp 1*√(k:ℝ))*Z) :=
        le_mul_of_one_le_right (mul_nonneg (oyBinomialCutAtom_nonneg k j ⟨hp.1.le,hp.2.le⟩) (Real.exp_pos _).le) hZ
      _ = (Real.exp 1*√(k:ℝ))*((A₁*A₂)*e) := by rw [← hBin]; ring
      _ ≤ (Real.exp 1*√(k:ℝ))*((A*B)/(√r*√s)) := mul_le_mul_of_nonneg_left hProduct (by positivity)
      _ = _ := by
        change _ = (Real.exp 1*(A*B))/√V
        rw [hS]; field_simp [(Real.sqrt_pos.mpr hK).ne',(Real.sqrt_pos.mpr hV₀).ne']
  · rw [oyBinomialCutAtom,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj),Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    change 0 ≤ (Real.exp 1*(A*B))/√V
    positivity

/-- Any fixed polynomial weight in the normalized displacement can be
absorbed into the same reciprocal-square-root local atom bound. -/
theorem exists_oyBinomialCutAtom_centered_pow_le_inv_sqrt (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} {p : ℝ}, p ∈ Set.Ioo 0 1 → 1 ≤ (k:ℝ)*p*(1-p) → ∀ j : ℕ,
      oyBinomialCutAtom k j p*(1+|(j:ℝ)-(k:ℝ)*p|/√((k:ℝ)*p*(1-p)))^m ≤
        C/√((k:ℝ)*p*(1-p)) := by
  obtain ⟨B,hB,hE⟩ := exists_oyBinomialCutAtom_exp_le_inv_sqrt
  let C := (√2)^m*(m.factorial:ℝ)*Real.exp 1
  refine ⟨C*B,by positivity,?_⟩
  intro k p hp hV j
  let V := (k:ℝ)*p*(1-p)
  let d := |(j:ℝ)-(k:ℝ)*p|
  let w := d/√(2*V)
  have hV₀ : 0 < V := zero_lt_one.trans_le hV
  have hW : 0 ≤ w := by positivity
  have he : d/√V = √2*w := by
    unfold w
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp [(Real.sqrt_pos.mpr hV₀).ne']
  have hw : 1+d/√V ≤ √2*(1+w) := by
    rw [he,mul_add,mul_one]
    have h := Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)
    linarith
  have hA : 0 ≤ oyBinomialCutAtom k j p := oyBinomialCutAtom_nonneg k j ⟨hp.1.le,hp.2.le⟩
  have hPow := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m) : 0 < (m.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (x := 1+w) (by positivity : 0 ≤ 1+w) m)
  change oyBinomialCutAtom k j p*(1+d/√V)^m ≤ _
  calc
    _ ≤ oyBinomialCutAtom k j p*(√2*(1+w))^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw _) hA
    _ = (√2)^m*(oyBinomialCutAtom k j p*(1+w)^m) := by rw [mul_pow]; ring
    _ ≤ (√2)^m*(oyBinomialCutAtom k j p*(Real.exp (1+w)*(m.factorial:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hA) (by positivity)
    _ = C*(oyBinomialCutAtom k j p*Real.exp w) := by rw [Real.exp_add]; unfold C; ring
    _ ≤ C*(B/√V) := mul_le_mul_of_nonneg_left (hE hp hV j) (by positivity)
    _ = _ := by ring

end HalfSpaceKPZ.Polymer
