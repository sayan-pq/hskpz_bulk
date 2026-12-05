module

public import HalfSpaceKPZ.Polymer.ReversibleChainConditionalFourth
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # The bidirectional fourth-moment estimate on a uniform reversible chain -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem add_fourth_le (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,show (8:ℝ)=2*4 by norm_num]
  have h : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  norm_num
  nlinarith only [sq_nonneg (a^2-b^2)]

private theorem sub_fourth_le (a b : ℝ) : (a-b)^4 ≤ 8*(a^4+b^4) := by
  simpa only [sub_eq_add_neg, show (4:ℕ) = 2*2 by decide, pow_mul, neg_sq] using add_fourth_le a (-b)

/-- A forecast error has at most sixteen times the fourth moment of the
increment, since conditional expectation itself contracts that moment. -/
theorem integral_fourth_sub_condExp_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    (∫ x, (f x-μ[f|m] x)^4 ∂μ) ≤ 16*∫ x, f x^4 ∂μ := by
  let _ : MeasurableSpace Ω := m₀
  let g := μ[f|m]
  have hfg : Integrable (fun x ↦ f x^4+g x^4) μ :=
    (integrable_fourth_of_memLp hf).add <| integrable_fourth_of_memLp (hf.condExp (by norm_num))
  have hLe := integral_mono_of_nonneg
    (Eventually.of_forall fun x ↦ (show 0 ≤ (f x-g x)^4 by positivity)) (hfg.const_mul 8)
    (Eventually.of_forall fun x ↦ sub_fourth_le (f x) (g x))
  have he : (∫ x, 8*(f x^4+g x^4) ∂μ) =
      8*((∫ x, f x^4 ∂μ)+(∫ x, g x^4 ∂μ)) := by
    rw [integral_const_mul,integral_add (integrable_fourth_of_memLp hf)
      (integrable_fourth_of_memLp (hf.condExp (by norm_num)))]
  have hBound := integral_fourth_condExp_le μ hm hf
  exact (hLe.trans_eq he).trans (by linarith only [hBound])

/-- The finite sum of orthogonal martingale increments has a fourth-moment
bound quadratic in the number of steps. -/
theorem integral_fourth_martingale_sum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : ℕ → Ω → ℝ) (m : ℕ) (hD : ∀ j, MemLp (D j) 4 μ)
    (hOrth : ∀ j < m, (∫ x, (∑ i ∈ Finset.range j, D i x)^3*D j x ∂μ) = 0)
    (L : ℝ) (hL : 0 ≤ L)
    (hMom : ∀ j < m, (∫ x, D j x^4 ∂μ) ≤ 16*L) :
    (∫ x, (∑ j ∈ Finset.range m, D j x)^4 ∂μ) ≤ (16*(m:ℝ))^2*L := by
  classical
  let B (j : ℕ) : Ω → ℝ := if j < m then D j else 0
  let S (j : ℕ) (x : Ω) := ∑ i ∈ Finset.range j, B i x
  have hB (j : ℕ) : MemLp (B j) 4 μ := by
    by_cases hj : j < m
    · simpa only [B,ite_eq_left hj] using hD j
    · simpa only [B,ite_eq_right hj] using (MemLp.zero : MemLp (0 : Ω → ℝ) 4 μ)
  have hRec (j : ℕ) : S (j+1) = fun x ↦ S j x + B j x := by
    funext x
    simp only [S,Finset.sum_range_succ]
  have hS (j : ℕ) : MemLp (S j) 4 μ := by
    induction j with
    | zero => simpa only [S,Finset.range_zero,Finset.sum_empty] using
        (MemLp.zero' : MemLp (fun _ : Ω ↦ (0:ℝ)) 4 μ)
    | succ j ih =>
      rw [hRec]
      exact ih.add (hB j)
  have hEq (j : ℕ) (hj : j ≤ m) (x : Ω) : S j x = ∑ i ∈ Finset.range j, D i x := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [B, ite_eq_left ((Finset.mem_range.mp hi).trans_le hj)]
  have ho (j : ℕ) : (∫ x, S j x^3*B j x ∂μ) = 0 := by
    by_cases hj : j < m
    · simp only [hEq j hj.le, B, ite_eq_left hj, hOrth j hj]
    · simp only [B,ite_eq_right hj,Pi.zero_apply,mul_zero,integral_zero]
  have hF := sqrt_fourthMoment_martingale_sum_le μ S B (by funext x; simp [S])
    hRec (fun j ↦ (hS j).aestronglyMeasurable) (fun j ↦ (hB j).aestronglyMeasurable)
    (fun j ↦ integrable_fourth_of_memLp (hS j)) (fun j ↦ integrable_fourth_of_memLp (hB j)) ho m
  have hSum : (∑ j ∈ Finset.range m, √(∫ x, B j x^4 ∂μ)) ≤ (m:ℝ)*(4*√L) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range m, 4*√L := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        calc
          _ ≤ √(16*L) := sqrt_le_sqrt (by simpa only [B,ite_eq_left hj'] using hMom j hj')
          _ = _ := by
            rw [Real.sqrt_mul (by norm_num : 0 ≤ (16:ℝ)), show (16:ℝ) = 4^2 by norm_num,
              Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hR : √(∫ x, S m x^4 ∂μ) ≤ (16*(m:ℝ))*√L := by
    refine hF.trans ((mul_le_mul_of_nonneg_left hSum (by norm_num)).trans_eq ?_)
    ring
  have h₀ : 0 ≤ ∫ x, S m x^4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have h := pow_le_pow_left₀ (sqrt_nonneg _) hR 2
  rw [Real.sq_sqrt h₀, mul_pow, Real.sq_sqrt hL] at h
  simpa only [hEq m le_rfl] using h

/-- The discrete forward and backward endpoint identity turns two
martingale fourth-moment bounds and two drift bounds into a bound for
the unsmoothed endpoint increment. -/
theorem integral_fourth_reversible_endpoint_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D S T A B : Ω → ℝ} (hEq : ∀ ω, 2*D ω = (S ω-T ω)-(A ω-B ω))
    (iS : Integrable (fun x ↦ S x^4) μ) (iT : Integrable (fun x ↦ T x^4) μ)
    (iA : Integrable (fun x ↦ A x^4) μ) (iB : Integrable (fun x ↦ B x^4) μ) :
    (∫ ω, D ω^4 ∂μ) ≤ 4*((∫ ω, S ω^4 ∂μ)+(∫ ω, T ω^4 ∂μ) +
      ((∫ ω, A ω^4 ∂μ)+(∫ ω, B ω^4 ∂μ))) := by
  have h (ω : Ω) : D ω^4 ≤ 4*((S ω)^4+(T ω)^4+((A ω)^4+(B ω)^4)) := by
    have he : D ω^4 = ((S ω-T ω)-(A ω-B ω))^4/16 := by
      rw [← hEq]
      ring
    have hST := sub_fourth_le (S ω) (T ω)
    have hAB := sub_fourth_le (A ω) (B ω)
    have hAll := sub_fourth_le (S ω-T ω) (A ω-B ω)
    rw [he]
    linarith only [hST,hAB,hAll]
  let G (ω : Ω) := S ω^4+T ω^4+(A ω^4+B ω^4)
  have iG : Integrable G μ := (iS.add iT).add (iA.add iB)
  have hI : (∫ ω, D ω^4 ∂μ) ≤ ∫ ω, 4*G ω ∂μ :=
    integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ by positivity)
      (iG.const_mul 4) (Eventually.of_forall h)
  refine hI.trans_eq ?_
  rw [integral_const_mul]
  have hG : (∫ ω, G ω ∂μ) =
      (∫ ω, S ω^4+T ω^4 ∂μ)+(∫ ω, A ω^4+B ω^4 ∂μ) :=
    integral_add (iS.add iT) (iA.add iB)
  rw [hG,integral_add iS iT,integral_add iA iB]

end HalfSpaceKPZ.Polymer
