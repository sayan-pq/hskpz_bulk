module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsBridgeDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Order of the alternating log-gamma bridge transitions -/

public section

open Filter Real MeasureTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- One signed transition in the free zigzag reference law. -/
@[expose] noncomputable def zigzagLogGammaTransition (θ : ℝ) (i : ℕ) (x y : ℝ) : ℝ :=
  (logInverseGammaDensity θ 1 (-(zigzagSign i*(y-x)))).toReal

theorem zigzagLogGammaTransition_eq {θ : ℝ} (hθ : 0 < θ) (i : ℕ) (x y : ℝ) :
    zigzagLogGammaTransition θ i x y = (Gamma θ)⁻¹*
      exp (θ*(zigzagSign i*(y-x))-exp (zigzagSign i*(y-x))) := by
  have hΓ : 0 < Gamma θ := Gamma_pos_of_pos hθ
  unfold zigzagLogGammaTransition logInverseGammaDensity
  simp only [one_rpow,one_div,neg_neg,one_mul,neg_mul,neg_neg]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [mul_neg,neg_neg]

private theorem sum_exp_signed_differences_le (s : ℝ) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    exp (s*(y₁-x₁))+exp (s*(y₂-x₂)) ≤ exp (s*(y₂-x₁))+exp (s*(y₁-x₂)) := by
  simp only [mul_sub,exp_sub,div_eq_mul_inv,← exp_neg]
  have hProd : 0 ≤ (exp (-(s*x₁))-exp (-(s*x₂)))*(exp (s*y₂)-exp (s*y₁)) := by
    rcases le_total 0 s with hs | hs
    · exact mul_nonneg
        (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx hs))))
        (sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hs)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonpos_left hx hs))))
        (sub_nonpos.mpr (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy hs)))
  nlinarith only [hProd]

/-- Every alternating log-gamma link has nonnegative two-by-two minors
in the natural order of the heights. -/
theorem zigzagLogGammaTransition_mul_le {θ : ℝ} (hθ : 0 < θ) (i : ℕ)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    zigzagLogGammaTransition θ i x₁ y₂ * zigzagLogGammaTransition θ i x₂ y₁ ≤
      zigzagLogGammaTransition θ i x₁ y₁ * zigzagLogGammaTransition θ i x₂ y₂ := by
  simp only [zigzagLogGammaTransition_eq hθ]
  let s := zigzagSign i
  have h := sum_exp_signed_differences_le s hx hy
  have hExp : exp ((θ*(s*(y₂-x₁))-exp (s*(y₂-x₁)))+(θ*(s*(y₁-x₂))-exp (s*(y₁-x₂)))) ≤
      exp ((θ*(s*(y₁-x₁))-exp (s*(y₁-x₁)))+(θ*(s*(y₂-x₂))-exp (s*(y₂-x₂)))) := by
    apply exp_le_exp.mpr
    have hAffine : θ*(s*(y₂-x₁))+θ*(s*(y₁-x₂)) = θ*(s*(y₁-x₁))+θ*(s*(y₂-x₂)) := by ring
    linarith only [h,hAffine]
  have hΓ : 0 < Gamma θ := Gamma_pos_of_pos hθ
  simpa only [s,exp_add,mul_mul_mul_comm] using mul_le_mul_of_nonneg_left hExp
    (mul_nonneg (inv_nonneg.mpr hΓ.le) (inv_nonneg.mpr hΓ.le))

private theorem integral_sub_sub_add {a b c d : ℝ → ℝ} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hd : Integrable d) :
    (∫ x, a x-b x-c x+d x) = (∫ x, a x)-(∫ x, b x)-(∫ x, c x)+(∫ x, d x) := by
  calc
    _ = (∫ x, a x-b x-c x)+(∫ x, d x) := integral_add ((ha.sub hb).sub hc) hd
    _ = (∫ x, a x-b x)-(∫ x, c x)+(∫ x, d x) :=
      congrArg (fun z ↦ z+∫ x, d x) (integral_sub (f := fun x ↦ a x-b x) (ha.sub hb) hc)
    _ = _ := congrArg (fun z ↦ z-(∫ x, c x)+∫ x, d x) (integral_sub ha hb)

/-- Ordered likelihood ratios give ordered expectations after
normalization, including the case of unbounded ratios. -/
theorem integral_div_le_of_ordered_density {f g u : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hF : 0 < ∫ x, f x) (hG : 0 < ∫ x, g x)
    (mu : Measurable u) (hu : Monotone u) (hUnit : ∀ x, u x ∈ Set.Icc 0 1)
    (hCross : ∀ x y, x ≤ y → g x*f y ≤ f x*g y) :
    (∫ x, u x*f x)/(∫ x, f x) ≤ (∫ x, u x*g x)/(∫ x, g x) := by
  have hif : Integrable (fun x ↦ u x*f x) := hf.bdd_mul mu.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [norm_of_nonneg (hUnit x).1]; exact (hUnit x).2)
  have hig : Integrable (fun x ↦ u x*g x) := hg.bdd_mul mu.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [norm_of_nonneg (hUnit x).1]; exact (hUnit x).2)
  let F := ∫ x, f x
  let G := ∫ x, g x
  let U := ∫ x, u x*f x
  let V := ∫ x, u x*g x
  have hNon (x y : ℝ) : 0 ≤ (f x*g y-g x*f y)*(u y-u x) := by
    rcases le_total x y with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hCross x y h)) (sub_nonneg.mpr (hu h))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by simpa only [mul_comm] using hCross y x h)) (sub_nonpos.mpr (hu h))
  have hRow (x : ℝ) : 0 ≤ f x*V-(u x*f x)*G-g x*U+(u x*g x)*F := by
    have h := integral_nonneg (μ := volume) (f := fun y ↦ (f x*g y-g x*f y)*(u y-u x)) (hNon x)
    have hEq (y : ℝ) : (f x*g y-g x*f y)*(u y-u x) =
        f x*(u y*g y)-(u x*f x)*g y-g x*(u y*f y)+(u x*g x)*f y := by ring
    simp_rw [hEq] at h
    have hInt := integral_sub_sub_add (hig.const_mul (f x)) (hg.const_mul (u x*f x))
      (hif.const_mul (g x)) (hf.const_mul (u x*g x))
    rw [hInt,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at h
    exact h
  have h := integral_nonneg (μ := volume) (f := fun x ↦ f x*V-(u x*f x)*G-g x*U+(u x*g x)*F) hRow
  have hInt := integral_sub_sub_add (hf.mul_const V) (hif.mul_const G) (hg.mul_const U) (hig.mul_const F)
  rw [hInt,integral_mul_const,integral_mul_const,integral_mul_const,integral_mul_const] at h
  apply (div_le_div_iff₀ hF hG).mpr
  change U*G ≤ V*F
  change 0 ≤ F*V-U*G-G*U+V*F at h
  nlinarith only [h]

end HalfSpaceKPZ.Polymer
