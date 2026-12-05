module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesMoments
public import HalfSpaceKPZ.Polymer.VerticalContourShift

/-! # Pole-free contour shifts for Whittaker Barnes moments -/

public section

open Finset Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A uniform vertical exponential bound makes both horizontal closing
terms tend to zero along the integer heights. -/
theorem tendsto_barnes_horizontal_integral {F : ℂ → ℂ} {l r D p : ℝ} (hlr : l ≤ r)
    (hp : 0 < p) {K : ℕ} {e : ℝ} (he : |e| = 1)
    (hF : ∀ x ∈ Icc l r, ∀ y : ℝ, 1 ≤ |y| →
      ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ D*(1+|y|)^K*exp (-p*|y|)) :
    Tendsto (fun N : ℕ ↦ ∫ x in l..r, F ((x:ℂ)+((e*N:ℝ):ℂ)*Complex.I)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hN : Tendsto (fun N : ℕ ↦ p*(1+(N:ℝ))) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop hp
  have hT := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp hN).const_mul (D*(p⁻¹)^K*exp p*|r-l|)
  simp only [mul_zero] at hT
  have ht : Tendsto (fun N : ℕ ↦ (D*(1+(N:ℝ))^K*exp (-p*(N:ℝ)))*|r-l|) atTop (𝓝 0) := by
    refine hT.congr fun N ↦ ?_
    simp only [Function.comp_apply,mul_pow]
    have he : exp p*exp (-(p*(1+(N:ℝ)))) = exp (-p*(N:ℝ)) := by rw [← exp_add]; congr 1; ring
    rw [← he]
    calc
      _ = D*((p⁻¹)^K*p^K)*(1+(N:ℝ))^K*(exp p*exp (-(p*(1+(N:ℝ)))))*|r-l| := by ring
      _ = _ := by rw [← mul_pow,inv_mul_cancel₀ hp.ne',one_pow,mul_one]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hAbs : |e*(N:ℝ)| = N := by rw [abs_mul,he,abs_of_nonneg (by positivity),one_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' : x ∈ Icc l r := by simpa only [uIcc_of_le hlr] using uIoc_subset_uIcc hx
  simpa only [hAbs] using hF x hx' (e*N) (by simpa only [hAbs] using hN')

/-- Vertical Barnes moments are unchanged under shifts within the common
positive Gamma strip. -/
theorem whittakerBarnesMomentAt_eq_of_strip {n : ℕ} (a b : Fin (n+1) → ℝ)
    (k : ℕ) (t θ : ℝ) {l r : ℝ} (hlr : l ≤ r) (ha : ∀ i, 0 < a i+l)
    (hb : ∀ i, 0 < b i-r) (hθ : |θ| ≤ n*π) :
    whittakerBarnesMomentAt a b k t θ r = whittakerBarnesMomentAt a b k t θ l := by
  let F := whittakerBarnesIntegrand a b k t θ
  have hDiff : DifferentiableOn ℂ F {z | l ≤ z.re ∧ z.re ≤ r} := fun z hz ↦
    (differentiableAt_whittakerBarnesIntegrand a b k t θ z
      (fun i ↦ by linarith [ha i,hz.1]) (fun i ↦ by linarith [hb i,hz.2])).differentiableWithinAt
  have hInt (x : ℝ) (hx : x ∈ Icc l r) : Integrable (fun y : ℝ ↦ F ((x:ℂ)+(y:ℂ)*Complex.I)) :=
    integrable_whittakerBarnesIntegrand a b k t θ x (fun i ↦ by linarith [ha i,hx.1])
      (fun i ↦ by linarith [hb i,hx.2]) hθ
  obtain ⟨D,hD,K,hK⟩ := exists_whittakerBarnesIntegrand_bound a b k ha hb hθ
  have hFor (x : ℝ) (hx : x ∈ Icc l r) (y : ℝ) : ‖F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      D*exp (|t| * (|l|+|r|))*(1+|y|)^K*exp (-π*|y|) := by
    have hAbs : |x| ≤ |l|+|r| := abs_le.mpr
      ⟨by linarith [hx.1,neg_abs_le l,abs_nonneg r],by linarith [hx.2,le_abs_self r,abs_nonneg l]⟩
    have hT : t*x ≤ |t| * (|l|+|r|) := (le_abs_self (t*x)).trans (by rw [abs_mul]; gcongr)
    have hE := exp_le_exp.mpr hT
    refine (hK t x hx y).trans ?_
    gcongr
  have hV (x : ℝ) (hx : x ∈ Icc l r) : Tendsto (fun N : ℕ ↦ symmetricVerticalIntegral F x N) atTop
      (𝓝 (∫ y : ℝ, F ((x:ℂ)+(y:ℂ)*Complex.I))) :=
    intervalIntegral_tendsto_integral (hInt x hx) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hH (e : ℝ) (he : |e| = 1) := tendsto_barnes_horizontal_integral hlr pi_pos he (fun x hx y _ ↦ hFor x hx y)
  have h := verticalIntegral_limits_eq_of_horizontal_decay hlr hDiff (hV l ⟨le_rfl,hlr⟩) (hV r ⟨hlr,le_rfl⟩)
    (by simpa only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_natCast] using hH (-1) (by norm_num))
    (by simpa only [one_mul,Complex.ofReal_natCast] using hH 1 (by norm_num))
  unfold whittakerBarnesMomentAt
  rw [h]

/-- Translating the contour by one unit transfers the common increment
from the right Gamma parameters to the left ones. -/
theorem whittakerBarnesMomentAt_add_one_eq {n : ℕ} (a b : Fin (n+1) → ℝ) (t θ : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hθ : |θ| ≤ n*π) :
    whittakerBarnesMomentAt a (fun i ↦ b i+1) 0 t θ 0 =
      Complex.exp ((t:ℂ)+(θ:ℂ)*Complex.I)*whittakerBarnesMomentAt (fun i ↦ a i+1) b 0 t θ 0 := by
  rw [whittakerBarnesMomentAt_eq_of_strip (fun i ↦ a i+1) b 0 t θ (by norm_num : (-1:ℝ) ≤ 0)
    (fun i ↦ by linarith [ha i]) (fun i ↦ by linarith [hb i]) hθ]
  unfold whittakerBarnesMomentAt
  rw [← mul_left_comm]
  conv_rhs => rw [← integral_const_mul]
  apply congrArg ((2*(π:ℂ))⁻¹ * ·)
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  unfold whittakerBarnesIntegrand whittakerBarnesGammaProduct
  simp only [pow_zero,one_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_zero,zero_add,
    Complex.ofReal_neg]
  let z := (y:ℂ)*Complex.I
  let w := (t:ℂ)+(θ:ℂ)*Complex.I
  have hA (i : Fin (n+1)) : (a i:ℂ)+1+(-1+z) = (a i:ℂ)+z := by ring
  have hB (i : Fin (n+1)) : (b i:ℂ)-(-1+z) = (b i:ℂ)+1-z := by ring
  change Complex.exp (w*z)*((∏ i, Complex.Gamma ((a i:ℂ)+z)) *
    ∏ i, Complex.Gamma ((b i:ℂ)+1-z)) = Complex.exp w*(Complex.exp (w*(-1+z))*
      ((∏ i, Complex.Gamma ((a i:ℂ)+1+(-1+z))) * ∏ i, Complex.Gamma ((b i:ℂ)-(-1+z))))
  simp_rw [hA,hB,← mul_assoc,← Complex.exp_add]
  rw [show w+w*(-1+z) = w*z by ring]

end HalfSpaceKPZ.Polymer
