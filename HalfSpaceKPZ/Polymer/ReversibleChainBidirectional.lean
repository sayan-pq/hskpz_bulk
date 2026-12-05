module

public import HalfSpaceKPZ.Polymer.ReversibleChainEndpointMoment

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # A fourth-moment estimate from both Markov forecasts -/

noncomputable section

public section

open Filter MeasureTheory Set Real
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem conditional_forecast_fourthBounds {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (x y P : Ω → ℝ) (hx : MemLp x 4 μ) (hy : MemLp y 4 μ) (hP : MemLp P 4 μ)
    (mx : AEStronglyMeasurable[m] x μ) (mP : AEStronglyMeasurable[m] P μ)
    (hCE : μ[y|m] =ᵐ[μ] P) (L : ℝ) (hStep : (∫ ω, (y ω-x ω)^4 ∂μ) ≤ L) :
    μ[y-P|m] =ᵐ[μ] 0 ∧
      (∫ ω, (y ω-P ω)^4 ∂μ) ≤ 16*L ∧ (∫ ω, (P ω-x ω)^4 ∂μ) ≤ L := by
  let _ : MeasurableSpace Ω := m₀
  have ix := hx.integrable (by norm_num : 1 ≤ (4:ℝ≥0∞))
  have iy := hy.integrable (by norm_num : 1 ≤ (4:ℝ≥0∞))
  have iP := hP.integrable (by norm_num : 1 ≤ (4:ℝ≥0∞))
  have hP₀ := condExp_of_aestronglyMeasurable' hm mP iP
  have hX₀ := condExp_of_aestronglyMeasurable' hm mx ix
  have hD₀ : μ[y-P|m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub iy iP m,hCE,hP₀] with ω hw hyw hPw
    change μ[y-P|m] ω = 0
    rw [hw]
    change μ[y|m] ω-μ[P|m] ω = 0
    rw [hyw,hPw,sub_self]
  have hΔ : μ[y-x|m] =ᵐ[μ] P-x := by
    filter_upwards [condExp_sub iy ix m,hCE,hX₀] with ω hw hyw hxw
    rw [hw]
    change μ[y|m] ω-μ[x|m] ω = P ω-x ω
    rw [hyw,hxw]
  have h₁ : (∫ ω, (y ω-P ω)^4 ∂μ) =
      ∫ ω, ((y-x) ω-μ[y-x|m] ω)^4 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hΔ] with ω hω
    change (y ω-P ω)^4 = (y ω-x ω-μ[y-x|m] ω)^4
    rw [hω]
    change (y ω-P ω)^4 = (y ω-x ω-(P ω-x ω))^4
    ring
  have h₂ : (∫ ω, (P ω-x ω)^4 ∂μ) = ∫ ω, (μ[y-x|m] ω)^4 ∂μ := by
    apply integral_congr_ae
    exact hΔ.mono fun ω hω ↦ congrArg (fun z : ℝ ↦ z^4) hω.symm
  refine ⟨hD₀,?_ ,?_⟩
  · rw [h₁]
    exact (integral_fourth_sub_condExp_le μ hm (hy.sub hx)).trans
      (mul_le_mul_of_nonneg_left hStep (by norm_num))
  · rw [h₂]
    exact (integral_fourth_condExp_le μ hm (hy.sub hx)).trans hStep

private theorem aestronglyMeasurable_sum_subspace {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} {m : MeasurableSpace Ω} {ι : Type*}
    (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) μ) :
    AEStronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using aestronglyMeasurable_const (b := (0:ℝ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private theorem memLp_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ i, MemLp (f i) 4 μ) :
    MemLp (fun ω ↦ ∑ i ∈ Finset.range n, f i ω) 4 μ := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using
      (MemLp.zero' : MemLp (fun _ : Ω ↦ (0:ℝ)) 4 μ)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hf n)

/-- A reversible refinement with adjacent fourth moments at most L
has endpoint fourth moment at most 2056 times m² times L. The two
conditional expectations use the same forecast at a given state. -/
theorem integral_fourth_bidirectional_chain_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X P : ℕ → Ω → ℝ) (past future : ℕ → MeasurableSpace Ω)
    (hp : ∀ j, past j ≤ m₀) (hq : ∀ j, future j ≤ m₀)
    (hX : ∀ j, MemLp (X j) 4 μ) (hP : ∀ j, MemLp (P j) 4 μ)
    (mPast : ∀ j i, i ≤ j → AEStronglyMeasurable[past j] (X i) μ ∧ AEStronglyMeasurable[past j] (P i) μ)
    (m : ℕ) (hm : 0 < m)
    (mFuture : ∀ j i, j ≤ i → i ≤ m →
      AEStronglyMeasurable[future j] (X i) μ ∧ AEStronglyMeasurable[future j] (P i) μ)
    (L : ℝ) (hL : 0 ≤ L)
    (hLocal : ∀ j < m, (∫ ω, (X (j+1) ω-X j ω)^4 ∂μ) ≤ L)
    (hCEp : ∀ j < m, μ[X (j+1)|past j] =ᵐ[μ] P j)
    (hCEq : ∀ j < m, μ[X j|future (j+1)] =ᵐ[μ] P (j+1)) :
    (∫ ω, (X m ω-X 0 ω)^4 ∂μ) ≤ 2056*(m:ℝ)^2*L := by
  let F (j : ℕ) := X (j+1)-P j
  let B (j : ℕ) := X (m-j-1)-P (m-j)
  have hForward (j : ℕ) (hj : j < m) := conditional_forecast_fourthBounds μ (hp j)
    (X j) (X (j+1)) (P j) (hX j) (hX (j+1)) (hP j)
    (mPast j j le_rfl).1 (mPast j j le_rfl).2 (hCEp j hj) L (hLocal j hj)
  have hBackward (j : ℕ) (hj : j < m) := conditional_forecast_fourthBounds μ (hq (j+1))
    (X (j+1)) (X j) (P (j+1)) (hX (j+1)) (hX j) (hP (j+1))
    (mFuture (j+1) (j+1) le_rfl (by omega)).1 (mFuture (j+1) (j+1) le_rfl (by omega)).2 (hCEq j hj) L
    (by simpa only [← neg_sub (X (j+1) _) (X j _), show (4:ℕ)=2*2 by decide,pow_mul,neg_sq] using hLocal j hj)
  have mF (j : ℕ) : MemLp (F j) 4 μ := (hX (j+1)).sub (hP j)
  have mB (j : ℕ) : MemLp (B j) 4 μ := (hX (m-j-1)).sub (hP (m-j))
  have hFor : (∫ ω, (∑ j ∈ Finset.range m, F j ω)^4 ∂μ) ≤ (16*(m:ℝ))^2*L := by
    refine integral_fourth_martingale_sum_le μ F m mF (fun j hj ↦ ?_) L hL
      (fun j hj ↦ (hForward j hj).2.1)
    apply integral_cubic_mul_eq_zero_of_condExp μ (hp j) (memLp_sum j F mF) (mF j)
      (aestronglyMeasurable_sum_subspace (Finset.range j) F (fun i hi ↦ ?_)) (hForward j hj).1
    have hi' := Finset.mem_range.mp hi
    exact (mPast j (i+1) (by omega)).1.sub (mPast j i hi'.le).2
  have hBack : (∫ ω, (∑ j ∈ Finset.range m, B j ω)^4 ∂μ) ≤ (16*(m:ℝ))^2*L := by
    refine integral_fourth_martingale_sum_le μ B m mB (fun j hj ↦ ?_) L hL (fun j hj ↦ ?_)
    · have he : m-j-1+1 = m-j := by omega
      have hCE : μ[B j|future (m-j)] =ᵐ[μ] 0 := by
        simpa only [B,he] using (hBackward (m-j-1) (by omega)).1
      apply integral_cubic_mul_eq_zero_of_condExp μ (hq (m-j)) (memLp_sum j B mB) (mB j)
        (aestronglyMeasurable_sum_subspace (Finset.range j) B (fun i hi ↦ ?_)) hCE
      have hi' := Finset.mem_range.mp hi
      exact (mFuture (m-j) (m-i-1) (by omega) (by omega)).1.sub
        (mFuture (m-j) (m-i) (by omega) (by omega)).2
    · have he : m-j-1+1 = m-j := by omega
      change (∫ x, (X (m-j-1) x-P (m-j) x)^4 ∂μ) ≤ 16*L
      simpa only [he] using (hBackward (m-j-1) (by omega)).2.1
  have hMid (ω : Ω) :
      (∑ j ∈ Finset.range m, B j ω) = ∑ j ∈ Finset.range m, (X j ω-P (j+1) ω) := by
    calc
      _ = ∑ j ∈ Finset.range m, (X (m-1-j) ω-P ((m-1-j)+1) ω) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        change X (m-j-1) ω-P (m-j) ω = _
        rw [show m-j-1 = m-1-j by omega,show m-j = (m-1-j)+1 by omega]
      _ = _ := Finset.sum_range_reflect (fun j ↦ X j ω-P (j+1) ω) m
  have hTel (ω : Ω) : 2*(X m ω-X 0 ω) =
      ((∑ j ∈ Finset.range m, F j ω)-(∑ j ∈ Finset.range m, B j ω))-
        ((P m ω-X m ω)-(P 0 ω-X 0 ω)) := by
    rw [hMid]
    have he := reversible_chain_forward_sub_backward (fun j ↦ X j ω) (fun j ↦ P j ω) m
    change _ = ((∑ j ∈ Finset.range m, (X (j+1) ω-P j ω)) -
      (∑ j ∈ Finset.range m, (X j ω-P (j+1) ω))) - _
    rw [show ((∑ j ∈ Finset.range m, (X (j+1) ω-P j ω)) -
      (∑ j ∈ Finset.range m, (X j ω-P (j+1) ω))) =
        (X m ω+P m ω)-(X 0 ω+P 0 ω) from he]
    ring
  have hDrift₀ := (hForward 0 hm).2.2
  have hDriftm : (∫ ω, (P m ω-X m ω)^4 ∂μ) ≤ L := by
    simpa only [show m-1+1=m by omega] using (hBackward (m-1) (by omega)).2.2
  have hBound := integral_fourth_reversible_endpoint_le μ hTel
    (integrable_fourth_of_memLp (memLp_sum m F mF)) (integrable_fourth_of_memLp (memLp_sum m B mB))
    (integrable_fourth_of_memLp ((hP m).sub (hX m))) (integrable_fourth_of_memLp ((hP 0).sub (hX 0)))
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₂ := pow_le_pow_left₀ zero_le_one hm' 2
  have hLm := mul_le_mul_of_nonneg_right hm₂ hL
  exact hBound.trans (by nlinarith only [hFor,hBack,hDrift₀,hDriftm,hLm])

end HalfSpaceKPZ.Polymer
