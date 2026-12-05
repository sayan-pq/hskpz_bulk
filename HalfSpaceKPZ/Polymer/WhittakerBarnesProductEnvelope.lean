module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesGammaBounds
import HalfSpaceKPZ.Polymer.ACQGammaContourBounds
import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds
import Mathlib.MeasureTheory.Integral.Pi

/-! # Polynomial and exponential bounds for Barnes contour products -/

public section

open Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- A complex integrand bounded by a polynomial times a prescribed
exponential rate, in units of `π/2`. -/
@[expose] def BarnesProductEnvelope {Ω : Type*} (B r : Ω → ℝ) (f : Ω → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ x, ‖f x‖ ≤ C*(B x)^k*exp (π/2*r x)

namespace BarnesProductEnvelope

theorem rate_mono {Ω : Type*} {B r s : Ω → ℝ} {f : Ω → ℂ}
    (h : BarnesProductEnvelope B r f) (hB : ∀ x, 0 ≤ B x) (hrs : ∀ x, r x ≤ s x) :
    BarnesProductEnvelope B s f := by
  obtain ⟨C,hC,k,hK⟩ := h
  refine ⟨C,hC,k,fun x ↦ (hK x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hrs x) (by positivity))) (mul_nonneg hC.le (pow_nonneg (hB x) _))

theorem prod {Ω J : Type*} {B : Ω → ℝ} (s : Finset J)
    {r : J → Ω → ℝ} {f : J → Ω → ℂ} (h : ∀ j ∈ s, BarnesProductEnvelope B (r j) (f j)) :
    BarnesProductEnvelope B (fun x ↦ ∑ j ∈ s, r j x) (fun x ↦ ∏ j ∈ s, f j x) := by
  classical
  let C (j : J) : ℝ := if hj : j ∈ s then (h j hj).choose else 1
  have hC (j : J) (hj : j ∈ s) : 0 < C j := by
    simpa only [C,dite_eq_left hj] using (h j hj).choose_spec.1
  let K (j : J) : ℕ := if hj : j ∈ s then (h j hj).choose_spec.2.choose else 0
  have hK (j : J) (hj : j ∈ s) (x : Ω) : ‖f j x‖ ≤ C j*(B x)^(K j)*exp (π/2*r j x) := by
    simpa only [C,K,dite_eq_left hj] using (h j hj).choose_spec.2.choose_spec x
  refine ⟨∏ j ∈ s, C j,prod_pos hC,∑ j ∈ s, K j,fun x ↦ ?_⟩
  rw [norm_prod]
  calc
    _ ≤ ∏ j ∈ s, C j*(B x)^(K j)*exp (π/2*r j x) :=
      prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ hK j hj x
    _ = _ := by rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,← exp_sum,← mul_sum]

theorem mul {Ω : Type*} {B r s : Ω → ℝ} (hB : ∀ x, 0 ≤ B x) {f g : Ω → ℂ}
    (hf : BarnesProductEnvelope B r f) (hg : BarnesProductEnvelope B s g) :
    BarnesProductEnvelope B (fun x ↦ r x+s x) (fun x ↦ f x*g x) := by
  obtain ⟨C,hC,k,hK⟩ := hf
  obtain ⟨D,hD,l,hL⟩ := hg
  refine ⟨C*D,mul_pos hC hD,k+l,fun x ↦ ?_⟩
  rw [norm_mul]
  calc
    _ ≤ (C*(B x)^k*exp (π/2*r x))*(D*(B x)^l*exp (π/2*s x)) :=
      mul_le_mul (hK x) (hL x) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC.le (pow_nonneg (hB x) _)) (exp_nonneg _))
    _ = _ := by rw [pow_add,mul_add,exp_add]; ring

theorem of_constant_norm_bound {Ω : Type*} {B : Ω → ℝ} {f : Ω → ℂ} {C : ℝ}
    (hC : 0 < C) (h : ∀ x, ‖f x‖ ≤ C) : BarnesProductEnvelope B (fun _ ↦ 0) f := by
  exact ⟨C,hC,0,fun x ↦ by simpa only [pow_zero,mul_one,mul_zero,exp_zero] using h x⟩

theorem gamma {Ω : Type*} {B y : Ω → ℝ} (hB : ∀ x, 1+|y x| ≤ B x) {c : ℂ}
    (hc : 0 < c.re) :
    BarnesProductEnvelope B (fun x ↦ -|y x|) (fun x ↦ Complex.Gamma (c+((y x:ℝ):ℂ)*Complex.I)) := by
  obtain ⟨C,hC,k,h⟩ := exists_norm_Gamma_complex_shift_bound
    (b := c.re) (M := |c.im|) hc (abs_nonneg _)
  refine ⟨C,hC,k,fun x ↦ (h c ⟨le_rfl,le_rfl⟩ le_rfl (y x)).trans ?_⟩
  rw [show -(π*|y x|)/2 = π/2*(-|y x|) by ring]
  gcongr
  exact hB x

theorem gamma_inv {Ω : Type*} {B y : Ω → ℝ} (hB : ∀ x, 1+|y x| ≤ B x) {c : ℂ}
    (hc : 0 < c.re) :
    BarnesProductEnvelope B (fun x ↦ |y x|) (fun x ↦ (Complex.Gamma (c+((y x:ℝ):ℂ)*Complex.I))⁻¹) := by
  obtain ⟨C,hC,k,h⟩ := exists_norm_Gamma_inv_complex_shift_bound
    (b := c.re) (M := |c.im|) hc le_rfl (abs_nonneg _)
  refine ⟨C,hC,k,fun x ↦ (h c ⟨le_rfl,le_rfl⟩ le_rfl (y x)).trans ?_⟩
  rw [show (π*|y x|)/2 = π/2*|y x| by ring]
  gcongr
  exact hB x

theorem sine {Ω : Type*} {B y : Ω → ℝ} {c : ℂ} :
    BarnesProductEnvelope B (fun x ↦ 2*|y x|)
      (fun x ↦ Complex.sin ((π:ℂ)*(c+((y x:ℝ):ℂ)*Complex.I))) := by
  refine ⟨exp (π*|c.im|),exp_pos _,0,fun x ↦ (norm_complex_sin_le_exp_abs_im _).trans ?_⟩
  have h : ((π:ℂ)*(c+((y x:ℝ):ℂ)*Complex.I)).im = π*(c.im+y x) := by simp [Complex.mul_im]
  rw [h,pow_zero,mul_one,← exp_add,abs_mul,abs_of_pos pi_pos,
    show π/2*(2*|y x|) = π*|y x| by ring,← mul_add,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) pi_pos.le

theorem linear {Ω : Type*} {B y : Ω → ℝ} (hB : ∀ x, 1+|y x| ≤ B x) {c : ℂ} :
    BarnesProductEnvelope B (fun _ ↦ 0) (fun x ↦ c+((y x:ℝ):ℂ)*Complex.I) := by
  refine ⟨‖c‖+1,by positivity,1,fun x ↦ ?_⟩
  rw [pow_one,mul_zero,exp_zero,mul_one]
  calc
    _ ≤ ‖c‖+|y x| := by
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using
        norm_add_le c (((y x:ℝ):ℂ)*Complex.I)
    _ ≤ (‖c‖+1)*(1+|y x|) := by nlinarith [mul_nonneg (norm_nonneg c) (abs_nonneg (y x))]
    _ ≤ (‖c‖+1)*B x := mul_le_mul_of_nonneg_left (hB x) (by positivity)

theorem linear_inv {Ω : Type*} {B y : Ω → ℝ} {c : ℂ} (hc : 0 < c.re) :
    BarnesProductEnvelope B (fun _ ↦ 0) (fun x ↦ (c+((y x:ℝ):ℂ)*Complex.I)⁻¹) := by
  refine of_constant_norm_bound (inv_pos.mpr hc) fun x ↦ ?_
  rw [norm_inv]
  apply inv_anti₀ hc
  simpa only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,
    abs_of_pos hc] using Complex.abs_re_le_norm (c+((y x:ℝ):ℂ)*Complex.I)

private theorem one_add_sum_le_prod {J : Type*} (s : Finset J) (y : J → ℝ) (hy : ∀ j, 0 ≤ y j) :
    1+∑ j ∈ s, y j ≤ ∏ j ∈ s, (1+y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj,prod_insert hj]
    have hs : 0 ≤ ∑ i ∈ s, y i := sum_nonneg fun i _ ↦ hy i
    calc
      _ ≤ (1+y j)*(1+∑ i ∈ s, y i) := by nlinarith [mul_nonneg (hy j) hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [hy j])

/-- The polynomial-exponential majorant itself is integrable on a
finite product of real contours whenever its rate is strictly negative. -/
theorem integrable_bound {J : Type*} [Fintype J] (k : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) (hC : 0 ≤ C) :
    Integrable (fun x : J → ℝ ↦ C*(1+∑ j, |x j|)^k*exp (π/2*(-c*(∑ j, |x j|)))) := by
  let g (t : ℝ) := (1+|t|)^k*exp (-(π*c/2)*|t|)
  have hg : Integrable g := integrable_one_add_abs_pow_mul_exp_neg_abs k (by positivity)
  have hG : Integrable (fun x : J → ℝ ↦ ∏ j, g (x j)) :=
    Integrable.fintype_prod (μ := fun _ ↦ (volume : Measure ℝ)) (fun _ ↦ hg)
  have hM : Measurable (fun x : J → ℝ ↦ (∑ j, |x j|)) :=
    Finset.measurable_fun_sum _ fun j _ ↦ continuous_abs.measurable.comp (measurable_pi_apply j)
  have hF : Measurable (fun x : J → ℝ ↦ C*(1+∑ j, |x j|)^k*exp (π/2*(-c*(∑ j, |x j|)))) :=
    (measurable_const.mul ((measurable_const.add hM).pow_const _)).mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.mul hM)))
  refine (hG.const_mul C).mono' hF.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hB := one_add_sum_le_prod (univ : Finset J) (fun j ↦ |x j|) fun j ↦ abs_nonneg _
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [g,prod_mul_distrib,Finset.prod_pow,← exp_sum,← mul_sum]
  rw [show -(π*c/2)*(∑ j, |x j|) = π/2*(-c*(∑ j, |x j|)) by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hB _) (exp_nonneg _)) hC

theorem integrable {J : Type*} [Fintype J] {f : (J → ℝ) → ℂ}
    (hm : AEStronglyMeasurable f volume) {c : ℝ} (hc : 0 < c)
    (hf : BarnesProductEnvelope (fun x ↦ 1+∑ j, |x j|) (fun x ↦ -c*(∑ j, |x j|)) f) :
    Integrable f := by
  obtain ⟨C,hC,k,hK⟩ := hf
  exact (integrable_bound (J := J) k hc C hC.le).mono' hm (ae_of_all _ hK)

end BarnesProductEnvelope
end HalfSpaceKPZ.Polymer
