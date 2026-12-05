module

public import Mathlib.MeasureTheory.Function.L2Space

/-! # Fourth moments of discrete forward and backward martingales -/

noncomputable section

public section

open Filter MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private theorem fourthMoment_mixedCauchy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : Ω → ℝ} (ma : AEStronglyMeasurable a μ) (mb : AEStronglyMeasurable b μ)
    (ha : Integrable (fun x ↦ a x^4) μ) (hb : Integrable (fun x ↦ b x^4) μ) :
    (∫ x, a x^2*b x^2 ∂μ) ≤ √(∫ x, a x^4 ∂μ)*√(∫ x, b x^4 ∂μ) := by
  have hLp {f : Ω → ℝ} (mf : AEStronglyMeasurable f μ) (hf : Integrable (fun x ↦ f x^4) μ) :
      MemLp (fun x ↦ f x^2) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (mf.pow 2)).mpr
    convert hf using 1
    funext x
    change ‖f x^2‖^2 = f x^4
    rw [Real.norm_of_nonneg (sq_nonneg (f x))]
    ring
  have he : Real.HolderConjugate (2:ℝ) 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg he
    (Eventually.of_forall fun x ↦ sq_nonneg (a x)) (Eventually.of_forall fun x ↦ sq_nonneg (b x))
    (by simpa using hLp ma ha) (by simpa using hLp mb hb)
  have hPower (x : ℝ) : x^(2:ℝ) = x^2 := Real.rpow_natCast x 2
  simpa only [hPower, ← pow_mul, show (2:ℕ)*2=4 by decide, ← Real.sqrt_eq_rpow] using h

/-- Products of three factors from one fourth-integrable variable and
one from another are integrable. -/
theorem integrable_cubic_mul_of_fourth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : Ω → ℝ} (ma : AEStronglyMeasurable a μ) (mb : AEStronglyMeasurable b μ)
    (ha : Integrable (fun x ↦ a x^4) μ) (hb : Integrable (fun x ↦ b x^4) μ) :
    Integrable (fun x ↦ a x^3*b x) μ := by
  refine ((ha.const_mul 3).add hb).const_mul (1/4) |>.mono'
    ((ma.pow 3).mul mb) (Eventually.of_forall fun x ↦ ?_)
  change ‖a x^3*b x‖ ≤ (1/4)*(3*a x^4+b x^4)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hA (z : ℝ) : |z|^4 = z^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
  rw [← hA (a x), ← hA (b x)]
  have h : 0 ≤ (|b x|-|a x|)^2 * ((|b x|+|a x|)^2+2*|a x|^2) := by positivity
  nlinarith only [h]

/-- Fourth moments of a centered martingale increment grow at most linearly
after taking the square root of the fourth moment. -/
theorem sqrt_fourthMoment_add_of_cubic_orthogonal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : Ω → ℝ} (ma : AEStronglyMeasurable a μ) (mb : AEStronglyMeasurable b μ)
    (ha : Integrable (fun x ↦ a x^4) μ) (hb : Integrable (fun x ↦ b x^4) μ)
    (hOrth : (∫ x, a x^3*b x ∂μ) = 0) :
    √(∫ x, (a x+b x)^4 ∂μ) ≤ √(∫ x, a x^4 ∂μ) + 4*√(∫ x, b x^4 ∂μ) := by
  have hMix : Integrable (fun x ↦ a x^2*b x^2) μ := by
    refine ((ha.add hb).const_mul (1/2)).mono' ((ma.pow 2).mul (mb.pow 2)) (Eventually.of_forall fun x ↦ ?_)
    change ‖a x^2*b x^2‖ ≤ (1/2)*(a x^4+b x^4)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith only [sq_nonneg (a x^2-b x^2)]
  have hCube : Integrable (fun x ↦ a x^3*b x) μ :=
    integrable_cubic_mul_of_fourth μ ma mb ha hb
  let A := ∫ x, a x^4 ∂μ
  let B := ∫ x, b x^4 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hPoint (x : Ω) : (a x+b x)^4 ≤
      a x^4+4*(a x^3*b x)+8*(a x^2*b x^2)+3*b x^4 := by
    have h : 0 ≤ 2*(a x*b x-b x^2)^2 := by positivity
    nlinarith only [h]
  have hInt : (∫ x, (a x+b x)^4 ∂μ) ≤ A+8*(∫ x, a x^2*b x^2 ∂μ)+3*B := by
    let F : Ω → ℝ := fun x ↦ a x^4
    let G : Ω → ℝ := fun x ↦ 4*(a x^3*b x)
    let H : Ω → ℝ := fun x ↦ 8*(a x^2*b x^2)
    let J : Ω → ℝ := fun x ↦ 3*b x^4
    have iF : Integrable F μ := ha
    have iG : Integrable G μ := hCube.const_mul 4
    have iH : Integrable H μ := hMix.const_mul 8
    have iJ : Integrable J μ := hb.const_mul 3
    calc
      _ ≤ ∫ x, (F+G+H+J) x ∂μ := integral_mono_of_nonneg
        (Eventually.of_forall fun x ↦ by positivity) (((iF.add iG).add iH).add iJ)
        (Eventually.of_forall hPoint)
      _ = _ := by
        have h₄ : (∫ x, (F+G+H+J) x ∂μ) = (∫ x, (F+G+H) x ∂μ)+(∫ x, J x ∂μ) :=
          integral_add ((iF.add iG).add iH) iJ
        have h₃ : (∫ x, (F+G+H) x ∂μ) = (∫ x, (F+G) x ∂μ)+(∫ x, H x ∂μ) :=
          integral_add (iF.add iG) iH
        have h₂ : (∫ x, (F+G) x ∂μ) = (∫ x, F x ∂μ)+(∫ x, G x ∂μ) :=
          integral_add iF iG
        rw [h₄,h₃,h₂]
        simp only [F,G,H,J,integral_const_mul,hOrth,mul_zero,add_zero,A,B]
  have hAB : (∫ x, a x^2*b x^2 ∂μ) ≤ √A*√B := fourthMoment_mixedCauchy μ ma mb ha hb
  change √(∫ x, (a x+b x)^4 ∂μ) ≤ √A+4*√B
  calc
    _ ≤ √((√A+4*√B)^2) := by
      apply sqrt_le_sqrt
      have hEight : 8*(∫ x, a x^2*b x^2 ∂μ) ≤ 8*(√A*√B) :=
        mul_le_mul_of_nonneg_left hAB (by norm_num)
      refine hInt.trans ((add_le_add (add_le_add le_rfl hEight) le_rfl).trans ?_)
      nlinarith only [Real.sq_sqrt hA,Real.sq_sqrt hB,hB]
    _ = _ := Real.sqrt_sq (by positivity)

/-- Iterating the fourth-moment recurrence bounds the total martingale
fluctuation using the fourth moments of its individual increments. -/
theorem sqrt_fourthMoment_martingale_sum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S D : ℕ → Ω → ℝ) (h₀ : S 0 = 0)
    (hRec : ∀ j, S (j+1) = fun x ↦ S j x+D j x)
    (mS : ∀ j, AEStronglyMeasurable (S j) μ) (mD : ∀ j, AEStronglyMeasurable (D j) μ)
    (hS : ∀ j, Integrable (fun x ↦ S j x^4) μ) (hD : ∀ j, Integrable (fun x ↦ D j x^4) μ)
    (hOrth : ∀ j, (∫ x, S j x^3*D j x ∂μ) = 0) (n : ℕ) :
    √(∫ x, S n x^4 ∂μ) ≤ 4*∑ j ∈ Finset.range n, √(∫ x, D j x^4 ∂μ) := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [hRec,Finset.sum_range_succ,mul_add]
    exact (sqrt_fourthMoment_add_of_cubic_orthogonal μ (mS n) (mD n) (hS n) (hD n) (hOrth n)).trans
      (add_le_add ih le_rfl)

/-- Forward and backward martingale increments telescope to the difference
of the original and one-step-smoothed endpoint values. -/
theorem reversible_chain_forward_sub_backward (f P : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f (j+1)-P j)) - (∑ j ∈ Finset.range n, (f j-P (j+1))) =
      (f n + P n) - (f 0 + P 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    calc
      _ = ((∑ j ∈ Finset.range n, (f (j+1)-P j)) - (∑ j ∈ Finset.range n, (f j-P (j+1)))) +
          ((f (n+1)-P n) - (f n-P (n+1))) := by ring
      _ = _ := by rw [ih]; ring

end HalfSpaceKPZ.Polymer
