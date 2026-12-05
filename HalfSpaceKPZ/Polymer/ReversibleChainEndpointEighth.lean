module

public import HalfSpaceKPZ.Polymer.ReversibleChainConditionalEighth

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.Convex.Mul

/-! # The eighth-moment bound for a reversible path endpoint -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem sub_eighth_le (a b : ℝ) : (a-b)^8 ≤ 128*(a^8+b^8) := by
  have hc : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z^8) := (show Even (8:ℕ) by decide).convexOn_pow
  have h := hc.2 (mem_univ a) (mem_univ (-b))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)+1/2=1)
  change ((1/2:ℝ)*a+(1/2)*(-b))^8 ≤ (1/2)*a^8+(1/2)*(-b)^8 at h
  rw [show ((1/2:ℝ)*a+(1/2)*(-b))^8 = (a-b)^8 / 256 by ring,
    show (-b)^8 = b^8 by ring] at h
  linarith only [h]

/-- The difference from the conditional forecast costs at most a factor
256 in the eighth moment. -/
theorem integral_eighth_sub_condExp_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : MemLp f 8 μ) :
    (∫ x, (f x-μ[f|m] x)^8 ∂μ) ≤ 256*∫ x, f x^8 ∂μ := by
  let _ : MeasurableSpace Ω := m₀
  let g := μ[f|m]
  have hfg : Integrable (fun x ↦ f x^8+g x^8) μ :=
    (integrable_eighth_of_memLp hf).add <| integrable_eighth_of_memLp (hf.condExp (by norm_num))
  have hLe := integral_mono_of_nonneg
    (Eventually.of_forall fun x ↦ (show 0 ≤ (f x-g x)^8 by positivity)) (hfg.const_mul 128)
    (Eventually.of_forall fun x ↦ sub_eighth_le (f x) (g x))
  have he : (∫ x, 128*(f x^8+g x^8) ∂μ) =
      128*((∫ x, f x^8 ∂μ)+(∫ x, g x^8 ∂μ)) := by
    rw [integral_const_mul,integral_add (integrable_eighth_of_memLp hf)
      (integrable_eighth_of_memLp (hf.condExp (by norm_num)))]
  have hBound := integral_eighth_condExp_le μ hm hf
  exact (hLe.trans_eq he).trans (by linarith only [hBound])

private theorem fourthRoot_eighthMoment_sum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : ℕ → Ω → ℝ) (hD : ∀ j, MemLp (D j) 8 μ) (m : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (hOrth : ∀ j < m, (∫ x, (∑ i ∈ Finset.range j, D i x)^7*D j x ∂μ) = 0)
    (hMom : ∀ j < m, (∫ x, D j x^8 ∂μ) ≤ 256*L) :
    (∫ x, (∑ j ∈ Finset.range m, D j x)^8 ∂μ)^(1/4:ℝ) ≤ 256*(m:ℝ)*L^(1/4:ℝ) := by
  let S (j : ℕ) (x : Ω) := ∑ i ∈ Finset.range j, D i x
  have hRec (j : ℕ) : S (j+1) = fun x ↦ S j x + D j x := by
    funext x
    simp only [S,Finset.sum_range_succ]
  have hS (j : ℕ) : MemLp (S j) 8 μ := by
    induction j with
    | zero => simpa only [S,Finset.range_zero,Finset.sum_empty] using
        (MemLp.zero' : MemLp (fun _ : Ω ↦ (0:ℝ)) 8 μ)
    | succ j ih =>
      rw [hRec]
      exact ih.add (hD j)
  have hB (j : ℕ) (hj : j ≤ m) :
      (∫ x, S j x^8 ∂μ)^(1/4:ℝ) ≤ 256*(j:ℝ)*L^(1/4:ℝ) := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [hRec]
      have h := fourthRoot_eighthMoment_add_of_orthogonal μ (hS j) (hD j) (hOrth j (by omega))
      have hStep := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hMom j (by omega))
        (by norm_num : (0:ℝ) ≤ 1/4)
      have hRoot : (256:ℝ)^(1/4:ℝ) = 4 := by
        rw [show (256:ℝ) = 4^4 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
        norm_num
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 256) hL,hRoot] at hStep
      rw [Nat.cast_succ]
      exact h.trans (by nlinarith only [ih (by omega),hStep])
  exact hB m le_rfl

/-- Eighth moments of martingale sums grow at most as the fourth power
of the number of steps. -/
theorem integral_eighth_martingale_sum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : ℕ → Ω → ℝ) (m : ℕ) (hD : ∀ j, MemLp (D j) 8 μ)
    (hOrth : ∀ j < m, (∫ x, (∑ i ∈ Finset.range j, D i x)^7*D j x ∂μ) = 0)
    (L : ℝ) (hL : 0 ≤ L)
    (hMom : ∀ j < m, (∫ x, D j x^8 ∂μ) ≤ 256*L) :
    (∫ x, (∑ j ∈ Finset.range m, D j x)^8 ∂μ) ≤ (256*(m:ℝ))^4*L := by
  let A := ∫ x, (∑ j ∈ Finset.range m, D j x)^8 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hR := fourthRoot_eighthMoment_sum_le μ D hD m L hL hOrth hMom
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hA (1/4)) hR 4
  rw [mul_pow,← Real.rpow_mul_natCast hA,← Real.rpow_mul_natCast hL] at h
  norm_num at h
  exact h

/-- The same reversible endpoint decomposition bounds the eighth moment
using the two martingale sums and the two boundary drifts. -/
theorem integral_eighth_reversible_endpoint_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D S T A B : Ω → ℝ} (hEq : ∀ ω, 2*D ω = (S ω-T ω)-(A ω-B ω))
    (iS : Integrable (fun x ↦ S x^8) μ) (iT : Integrable (fun x ↦ T x^8) μ)
    (iA : Integrable (fun x ↦ A x^8) μ) (iB : Integrable (fun x ↦ B x^8) μ) :
    (∫ ω, D ω^8 ∂μ) ≤ 64*((∫ ω, S ω^8 ∂μ)+(∫ ω, T ω^8 ∂μ) +
      ((∫ ω, A ω^8 ∂μ)+(∫ ω, B ω^8 ∂μ))) := by
  have h (ω : Ω) : D ω^8 ≤ 64*((S ω)^8+(T ω)^8+((A ω)^8+(B ω)^8)) := by
    have he : D ω^8 = ((S ω-T ω)-(A ω-B ω))^8/256 := by
      rw [← hEq]
      ring
    have hST := sub_eighth_le (S ω) (T ω)
    have hAB := sub_eighth_le (A ω) (B ω)
    have hAll := sub_eighth_le (S ω-T ω) (A ω-B ω)
    rw [he]
    linarith only [hST,hAB,hAll]
  let G (ω : Ω) := S ω^8+T ω^8+(A ω^8+B ω^8)
  have iG : Integrable G μ := (iS.add iT).add (iA.add iB)
  have hI : (∫ ω, D ω^8 ∂μ) ≤ ∫ ω, 64*G ω ∂μ :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      (iG.const_mul 64) (Eventually.of_forall h)
  refine hI.trans_eq ?_
  rw [integral_const_mul]
  have hG : (∫ ω, G ω ∂μ) =
      (∫ ω, S ω^8+T ω^8 ∂μ)+(∫ ω, A ω^8+B ω^8 ∂μ) :=
    integral_add (iS.add iT) (iA.add iB)
  rw [hG,integral_add iS iT,integral_add iA iB]

end HalfSpaceKPZ.Polymer
