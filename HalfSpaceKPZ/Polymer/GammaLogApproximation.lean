module

public import HalfSpaceKPZ.Polymer.GammaPowerMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Mean-square linearization of a gamma logarithm -/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The error of linearizing the logarithm about one. -/
theorem log_sub_linear_abs_le {x : ℝ} (hx : 0 < x) :
    |log x - (x-1)| ≤ (x-1)^2 / x := by
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_sub_one_of_pos hx))]
  apply (le_div_iff₀ hx).mpr
  have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hx) hx.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at h
  nlinarith

private theorem log_sub_quadratic_abs_le {x : ℝ} (hx : 0 < x) :
    |log x - (x-1) + (x-1)^2/2| ≤ |x-1|^3 * (1+x⁻¹) := by
  let f (z : ℝ) := log z - (z-1) + (z-1)^2/2
  let S := Icc (min 1 x) (max 1 x)
  have hmin : 0 < min 1 x := lt_min zero_lt_one hx
  have hp (z : ℝ) (hz : z ∈ S) : 0 < z := hmin.trans_le hz.1
  have hderiv (z : ℝ) (hz : z ∈ S) : HasDerivWithinAt f ((z-1)^2/z) S z := by
    apply HasDerivAt.hasDerivWithinAt
    have h := ((hasDerivAt_log (hp z hz).ne').sub ((hasDerivAt_id z).sub_const 1)).add
      ((((hasDerivAt_id z).sub_const 1).pow 2).div_const 2)
    convert h using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
      field_simp [(hp z hz).ne']
      ring
  have hbound (z : ℝ) (hz : z ∈ S) : ‖(z-1)^2/z‖ ≤ |x-1|^2 * (1+x⁻¹) := by
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hp z hz).le), div_eq_mul_inv]
    apply mul_le_mul _ _ (inv_pos.mpr (hp z hz)).le (sq_nonneg _)
    · rw [← sq_abs (z-1)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      by_cases hh : 1 ≤ x
      · have hz' : 1 ≤ z ∧ z ≤ x := by simpa [S,min_eq_left hh,max_eq_right hh] using hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz'.1),abs_of_nonneg (sub_nonneg.mpr hh)]
        linarith [hz'.2]
      · have hh' := le_of_not_ge hh
        have hz' : x ≤ z ∧ z ≤ 1 := by simpa [S,min_eq_right hh',max_eq_left hh'] using hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz'.2),abs_of_nonpos (sub_nonpos.mpr hh')]
        linarith [hz'.1]
    · by_cases hh : 1 ≤ x
      · have hz' : 1 ≤ z := (min_eq_left hh) ▸ hz.1
        have hinv := inv_anti₀ zero_lt_one hz'
        norm_num at hinv
        linarith [inv_pos.mpr hx]
      · have hh' := le_of_not_ge hh
        have hz' : x ≤ z := (min_eq_right hh') ▸ hz.1
        linarith [inv_anti₀ hx hz']
  have hS : Convex ℝ S := convex_Icc _ _
  have h₁ : (1 : ℝ) ∈ S := ⟨min_le_left _ _, le_max_left _ _⟩
  have hxS : x ∈ S := ⟨min_le_right _ _, le_max_right _ _⟩
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound h₁ hxS
  have hf₁ : f 1 = 0 := by simp [f]
  rw [hf₁,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have hr : |x-1|^2 * (1+x⁻¹) * |x-1| = |x-1|^3 * (1+x⁻¹) := by ring
  exact h.trans_eq hr

private theorem integrable_gamma_inv_pow {a : ℝ} {n : ℕ} (ha : (n : ℝ) < a) :
    Integrable (fun x : ℝ ↦ (x⁻¹)^n) (gammaMeasure a 1) := by
  have h := integrable_gamma_rpow (r := -(n : ℝ)) (lt_of_le_of_lt (Nat.cast_nonneg n) ha) (by linarith)
  simpa only [rpow_neg_eq_inv_rpow, rpow_natCast] using h

private theorem integrable_gamma_natPow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x^n) (gammaMeasure a 1) := by
  have h := integrable_gamma_rpow (r := (n : ℝ)) ha (by positivity)
  simpa only [rpow_natCast] using h

/-- The normalized gamma variable has centered variance `1/a`. -/
theorem integral_gamma_relative_deviation_sq {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, (x/a-1)^2 ∂gammaMeasure a 1) = 1/a := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have h₁ : Integrable (fun x : ℝ ↦ (2/a)*x) (gammaMeasure a 1) :=
    (by simpa only [pow_one] using integrable_gamma_natPow ha 1 : Integrable (fun x : ℝ ↦ x) (gammaMeasure a 1)).const_mul _
  have h₂ := (integrable_gamma_natPow ha 2).const_mul (1/a^2)
  have hex (x : ℝ) : (x/a-1)^2 = (1/a^2)*x^2 - (2/a)*x + 1 := by
    field_simp
    ring
  simp_rw [hex]
  have hpart : Integrable (fun x : ℝ ↦ (1/a^2)*x^2 - (2/a)*x) (gammaMeasure a 1) := h₂.sub h₁
  rw [integral_add hpart (integrable_const _), integral_sub h₂ h₁]
  rw [integral_const_mul, integral_const_mul, integral_gamma_sq ha, integral_gamma_id ha]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- The fourth centered moment of the normalized gamma variable. -/
theorem integral_gamma_relative_deviation_fourth {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ (x/a-1)^4) (gammaMeasure a 1) ∧
    (∫ x : ℝ, (x/a-1)^4 ∂gammaMeasure a 1) = (3*a+6)/a^3 := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let c (n : ℕ) : ℝ := if n = 0 then 1 else if n = 1 then -4/a
    else if n = 2 then 6/a^2 else if n = 3 then -4/a^3 else 1/a^4
  have he (x : ℝ) : (x/a-1)^4 = ∑ n ∈ Finset.range 5, c n * x^n := by
    norm_num [c,Finset.sum_range_succ]
    field_simp
    ring
  have hint (n : ℕ) : Integrable (fun x : ℝ ↦ c n * x^n) (gammaMeasure a 1) :=
    (integrable_gamma_natPow ha n).const_mul _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun n _ ↦ hint n),?_⟩
  rw [integral_finsetSum _ (fun n _ ↦ hint n)]
  simp_rw [integral_const_mul, integral_gamma_natPow ha]
  norm_num [c, Finset.sum_range_succ, Finset.prod_range_succ]
  field_simp
  ring

/-- The fourth moment of the inverse relative deviation, which controls
the logarithm on the lower tail of the gamma law. -/
theorem integral_gamma_inverse_relative_deviation_fourth {a : ℝ} (ha : 4 < a) :
    Integrable (fun x : ℝ ↦ (a*x⁻¹-1)^4) (gammaMeasure a 1) ∧
    (∫ x : ℝ, (a*x⁻¹-1)^4 ∂gammaMeasure a 1) = (3*a^2+46*a+24)/((a-1)*(a-2)*(a-3)*(a-4)) := by
  let _ := isProbabilityMeasure_gammaMeasure (show 0 < a by linarith) zero_lt_one
  let c (n : ℕ) : ℝ := if n = 0 then 1 else if n = 1 then -4*a
    else if n = 2 then 6*a^2 else if n = 3 then -4*a^3 else a^4
  have he (x : ℝ) : (a*x⁻¹-1)^4 = ∑ n ∈ Finset.range 5, c n * (x⁻¹)^n := by
    norm_num [c,Finset.sum_range_succ]
    ring
  have hint (n : ℕ) (hn : n ∈ Finset.range 5) : Integrable (fun x : ℝ ↦ c n * (x⁻¹)^n) (gammaMeasure a 1) := by
    have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
    exact (integrable_gamma_inv_pow (hn'.trans_lt ha)).const_mul _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hint,?_⟩
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul]
  norm_num [c, Finset.sum_range_succ]
  simp_rw [← inv_pow]
  rw [integral_gamma_inv_natPow 4 (by norm_num; linarith),
    integral_gamma_inv_natPow 3 (by norm_num; linarith), integral_gamma_inv_sq (by linarith),
    integral_gamma_inv (by linarith)]
  norm_num [Finset.prod_range_succ]
  field_simp [(by linarith : a-1 ≠ 0), (by linarith : a-2 ≠ 0), (by linarith : a-3 ≠ 0),
    (by linarith : a-4 ≠ 0)]
  ring

private theorem gamma_relative_inverse_residue_moment {a : ℝ} (ha : 2 < a) :
    Integrable (fun x : ℝ ↦ ((x/a-1)^2 / (x/a))^2) (gammaMeasure a 1) ∧
    (∫ x : ℝ, ((x/a-1)^2 / (x/a))^2 ∂gammaMeasure a 1) =
      (3*a+2)/(a*(a-1)*(a-2)) := by
  have ha₀ : 0 < a := by linarith
  let _ := isProbabilityMeasure_gammaMeasure ha₀ zero_lt_one
  let p (x : ℝ) := (1/a^2)*x^2 - (4/a)*x + 6 - (4*a)*x⁻¹ + a^2*(x⁻¹)^2
  have he : (fun x : ℝ ↦ ((x/a-1)^2 / (x/a))^2) =ᵐ[gammaMeasure a 1] p := by
    filter_upwards [gammaMeasure_ae_pos a] with x hx
    dsimp [p]
    field_simp
    ring
  have h₁ : Integrable (fun x : ℝ ↦ (4/a)*x) (gammaMeasure a 1) :=
    (by simpa only [pow_one] using integrable_gamma_natPow ha₀ 1 : Integrable (fun x : ℝ ↦ x) (gammaMeasure a 1)).const_mul _
  have h₂ := (integrable_gamma_natPow ha₀ 2).const_mul (1/a^2)
  have hInv : Integrable (fun x : ℝ ↦ (4*a)*x⁻¹) (gammaMeasure a 1) :=
    (by simpa only [pow_one] using integrable_gamma_inv_pow (n := 1) (by norm_num; linarith : ((1 : ℕ) : ℝ) < a) :
      Integrable (fun x : ℝ ↦ x⁻¹) (gammaMeasure a 1)).const_mul _
  have hInvSq := (integrable_gamma_inv_pow (n := 2) (by norm_num; linarith : ((2 : ℕ) : ℝ) < a)).const_mul (a^2)
  have h₄ : Integrable (fun x : ℝ ↦ (1/a^2)*x^2 - (4/a)*x + 6) (gammaMeasure a 1) :=
    (h₂.sub h₁).add (integrable_const _)
  have h₅ : Integrable (fun x : ℝ ↦ (1/a^2)*x^2 - (4/a)*x + 6 - (4*a)*x⁻¹) (gammaMeasure a 1) :=
    h₄.sub hInv
  have hp : Integrable p (gammaMeasure a 1) := h₅.add hInvSq
  refine ⟨hp.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  unfold p
  have hpart : Integrable (fun x : ℝ ↦ (1/a^2)*x^2 - (4/a)*x) (gammaMeasure a 1) := h₂.sub h₁
  rw [integral_add h₅ hInvSq, integral_sub h₄ hInv, integral_add hpart (integrable_const _),
    integral_sub h₂ h₁]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [integral_const_mul (4/a) (fun x : ℝ ↦ x), integral_gamma_id ha₀, integral_gamma_sq ha₀,
    integral_gamma_inv (by linarith : 1 < a), integral_gamma_inv_sq ha]
  field_simp [(by linarith : a-1 ≠ 0), (by linarith : a-2 ≠ 0)]
  ring

/-- A centered gamma variable and its logarithm share their linearization
with a square-integrable residual of order `a⁻²`. -/
theorem integral_gamma_log_relative_error_sq {a : ℝ} (ha : 2 < a) :
    Integrable (fun x : ℝ ↦ (log (x/a) - (x/a-1))^2) (gammaMeasure a 1) ∧
    (∫ x : ℝ, (log (x/a) - (x/a-1))^2 ∂gammaMeasure a 1) ≤
      (3*a+2)/(a*(a-1)*(a-2)) := by
  obtain ⟨hi,he⟩ := gamma_relative_inverse_residue_moment ha
  have hle : ∀ᵐ x ∂gammaMeasure a 1,
      (log (x/a) - (x/a-1))^2 ≤ ((x/a-1)^2 / (x/a))^2 := by
    filter_upwards [gammaMeasure_ae_pos a] with x hx
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (log_sub_linear_abs_le (div_pos hx (by linarith))) 2
  have hs : AEStronglyMeasurable (fun x : ℝ ↦ (log (x/a) - (x/a-1))^2) (gammaMeasure a 1) := by
    fun_prop
  have hj : Integrable (fun x : ℝ ↦ (log (x/a) - (x/a-1))^2) (gammaMeasure a 1) :=
    hi.mono' hs (hle.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨hj, (integral_mono_ae hj hi hle).trans_eq he⟩

/-- First and second centered moments of the normalized gamma variable. -/
theorem gamma_relative_deviation_moments {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x/a-1) (gammaMeasure a 1) ∧
    Integrable (fun x : ℝ ↦ (x/a-1)^2) (gammaMeasure a 1) ∧
    (∫ x : ℝ, (x/a-1) ∂gammaMeasure a 1) = 0 := by
  let _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have hI : Integrable (fun x : ℝ ↦ x) (gammaMeasure a 1) := by
    simpa only [pow_one] using integrable_gamma_natPow ha 1
  have hu : Integrable (fun x : ℝ ↦ x/a-1) (gammaMeasure a 1) :=
    (hI.div_const a).sub (integrable_const 1)
  have hu₂ : Integrable (fun x : ℝ ↦ (x/a-1)^2) (gammaMeasure a 1) := by
    have hi := (integrable_gamma_natPow ha 2).const_mul (1/a^2)
    have hj := hI.const_mul (2/a)
    refine ((hi.sub hj).add (integrable_const 1)).congr ?_
    refine Eventually.of_forall fun x ↦ ?_
    change 1/a^2*x^2 - 2/a*x + 1 = (x/a-1)^2
    field_simp
    ring
  refine ⟨hu,hu₂,?_⟩
  rw [integral_sub (hI.div_const a) (integrable_const 1), integral_div, integral_gamma_id ha]
  simp [ha.ne']

private theorem young_abs_mul {q : ℝ} (hq : 0 < q) (v w : ℝ) :
    |v| * w ≤ q/2*w^2 + v^2/(2*q) := by
  have h := sq_nonneg (q*w - |v|)
  rw [sub_sq, sq_abs] at h
  apply (le_of_mul_le_mul_left ?_ (show 0 < 2*q by positivity))
  have he : (2*q) * (v^2/(2*q)) = v^2 := by field_simp
  rw [mul_add,he]
  nlinarith

/-- The gamma-log expectation has its second-order correction, with an error
of order `a⁻³ᐟ²`. This controls the drift of a diffusive initial row. -/
theorem integral_gamma_log_relative_drift_bound {a : ℝ} (ha : 4 ≤ a) :
    Integrable (fun x : ℝ ↦ log (x/a)) (gammaMeasure a 1) ∧
    |(∫ x : ℝ, log (x/a) ∂gammaMeasure a 1) + 1/(2*a)| ≤ 24/(a*sqrt a) := by
  have ha₀ : 0 < a := by linarith
  let _ := isProbabilityMeasure_gammaMeasure ha₀ zero_lt_one
  let q := sqrt a
  have hq : 0 < q := sqrt_pos.2 ha₀
  let u (x : ℝ) := x/a-1
  let r (x : ℝ) := log (x/a) - u x + (u x)^2/2
  let B (x : ℝ) := q/2 * ((u x)^4 + ((u x)^2/(x/a))^2) + (u x)^2/q
  obtain ⟨hfourth,hE₄⟩ := integral_gamma_relative_deviation_fourth ha₀
  obtain ⟨hInv,hEInv⟩ := gamma_relative_inverse_residue_moment (by linarith : 2 < a)
  obtain ⟨hu,hu₂,hUI⟩ := gamma_relative_deviation_moments ha₀
  have hBi : Integrable B (gammaMeasure a 1) :=
    ((hfourth.add hInv).const_mul (q/2)).add (hu₂.div_const q)
  have hr : ∀ᵐ x ∂gammaMeasure a 1, ‖r x‖ ≤ B x := by
    filter_upwards [gammaMeasure_ae_pos a] with x hx
    have hx' : 0 < x/a := div_pos hx ha₀
    have hTaylor := log_sub_quadratic_abs_le hx'
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |u x|^3 * (1+(x/a)⁻¹) := hTaylor
      _ = |u x| * (u x)^2 + |u x| * ((u x)^2/(x/a)) := by
        rw [show |u x|^3 = |u x| * (u x)^2 by rw [pow_succ',sq_abs]]
        ring
      _ ≤ (q/2*((u x)^2)^2 + (u x)^2/(2*q)) +
          (q/2*((u x)^2/(x/a))^2 + (u x)^2/(2*q)) :=
        add_le_add (young_abs_mul hq _ _) (young_abs_mul hq _ _)
      _ = B x := by unfold B; ring
  have hrI : Integrable r (gammaMeasure a 1) := hBi.mono' (by unfold r u; fun_prop) hr
  have hlog : Integrable (fun x : ℝ ↦ log (x/a)) (gammaMeasure a 1) := by
    refine ((hrI.add hu).sub (hu₂.div_const 2)).congr ?_
    exact Eventually.of_forall fun x ↦ by
      change r x + u x - (u x)^2/2 = log (x/a)
      unfold r
      ring
  refine ⟨hlog,?_⟩
  have hrE : (∫ x, r x ∂gammaMeasure a 1) = (∫ x, log (x/a) ∂gammaMeasure a 1) + 1/(2*a) := by
    unfold r
    have hpart : Integrable (fun x ↦ log (x/a) - u x) (gammaMeasure a 1) := hlog.sub hu
    rw [integral_add hpart (hu₂.div_const 2), integral_sub hlog hu, hUI, sub_zero, integral_div]
    change (∫ x, log (x/a) ∂gammaMeasure a 1) +
      (∫ x : ℝ, (x/a-1)^2 ∂gammaMeasure a 1) / 2 = _
    rw [integral_gamma_relative_deviation_sq ha₀]
    ring
  rw [← hrE, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hBi hr).trans
  have hBE : (∫ x, B x ∂gammaMeasure a 1) =
      q/2 * ((3*a+6)/a^3 + (3*a+2)/(a*(a-1)*(a-2))) + (1/a)/q := by
    unfold B
    have hi : Integrable (fun x ↦ (u x)^4 + ((u x)^2/(x/a))^2) (gammaMeasure a 1) :=
      hfourth.add hInv
    rw [integral_add (hi.const_mul _) (hu₂.div_const q), integral_const_mul, integral_add hfourth hInv,
      integral_div, hE₄, hEInv, integral_gamma_relative_deviation_sq ha₀]
  rw [hBE]
  have hA : (3*a+6)/a^3 ≤ 5/a^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ 2*a-6 by linarith) (sq_nonneg a)]
  have hB : (3*a+2)/(a*(a-1)*(a-2)) ≤ 16/a^2 := by
    have hlo : a^3/4 ≤ a*(a-1)*(a-2) := by
      have h : a/2*(a/2) ≤ (a-1)*(a-2) := by gcongr <;> linarith
      nlinarith [mul_le_mul_of_nonneg_left h ha₀.le]
    calc
      _ ≤ (4*a)/(a^3/4) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hlo
      _ = 16/a^2 := by field_simp; norm_num
  have hq₂ : q*q = a := by simpa only [pow_two] using sq_sqrt ha₀.le
  calc
    _ ≤ q/2 * (5/a^2 + 16/a^2) + (1/a)/q :=
      add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hA hB) (show 0 ≤ q/2 by positivity)) _
    _ ≤ 24/(a*sqrt a) := by
      change q/2 * (5/a^2 + 16/a^2) + (1/a)/q ≤ 24/(a*q)
      field_simp
      nlinarith [congrArg (fun x ↦ a*x) hq₂]

end HalfSpaceKPZ.Polymer
