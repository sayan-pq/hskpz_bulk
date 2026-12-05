module

public import HalfSpaceKPZ.Polymer.OConnellYorConsecutiveEndpointIncrement
import Mathlib.Analysis.Calculus.MeanValue

/-! # Quantitative derivatives of Poisson terminal weights in elapsed time -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyPoissonAtom_real_formula {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    oyPoissonAtom r.toNNReal (j:ℤ) = exp (-r)*r^j/(j.factorial:ℝ) := by
  rw [oyPoissonAtom_natCast,poissonMeasure_real_singleton,Real.coe_toNNReal _ hr]

/-- Differentiating a Poisson atom in its positive intensity takes the
backward finite difference in its integer index. The identity holds also
for the atom at zero and for the zero extension at negative indices. -/
theorem hasDerivAt_oyPoissonAtom_intensity {r : ℝ} (hr : 0 < r) (j : ℤ) :
    HasDerivAt (fun u : ℝ ↦ oyPoissonAtom u.toNNReal j)
      (oyPoissonAtom r.toNNReal (j-1)-oyPoissonAtom r.toNNReal j) r := by
  have hExp : HasDerivAt (fun u : ℝ ↦ exp (-u)) (-(exp (-r))) r := by
    simpa only [Pi.neg_apply,id_eq,mul_neg_one] using (hasDerivAt_id r).neg.exp
  by_cases hJ : j < 0
  · have hJ' : j-1 < 0 := by omega
    simp only [oyPoissonAtom,ite_eq_right (not_le.mpr hJ),ite_eq_right (not_le.mpr hJ'),sub_self]
    exact hasDerivAt_const _ _
  · have hj : 0 ≤ j := le_of_not_gt hJ
    have hNat : ∃ n : ℕ, j = (n:ℤ) := ⟨j.toNat,(Int.toNat_of_nonneg hj).symm⟩
    obtain ⟨n,rfl⟩ := hNat
    cases n with
    | zero =>
        have hEq : (fun u : ℝ ↦ exp (-u)) =ᶠ[𝓝 r] fun u ↦ oyPoissonAtom u.toNNReal (0:ℤ) := by
          filter_upwards [lt_mem_nhds hr] with u hu
          rw [show (0:ℤ) = ((0:ℕ):ℤ) from rfl,oyPoissonAtom_real_formula hu.le]
          simp
        convert hExp.congr_of_eventuallyEq hEq.symm using 1
        rw [show ((0:ℕ):ℤ)-1 = -1 by norm_num,
          show oyPoissonAtom r.toNNReal (-1:ℤ) = 0 by unfold oyPoissonAtom; simp]
        rw [oyPoissonAtom_real_formula hr.le]
        simp
    | succ n =>
        have hEq : (fun u : ℝ ↦ exp (-u)*u^(n+1)/((n+1).factorial:ℝ)) =ᶠ[𝓝 r]
            fun u ↦ oyPoissonAtom u.toNNReal ((n+1:ℕ):ℤ) := by
          filter_upwards [lt_mem_nhds hr] with u hu
          exact (oyPoissonAtom_real_formula hu.le (n+1)).symm
        have hPow : HasDerivAt (fun u : ℝ ↦ u^(n+1)) (((n:ℝ)+1)*r^n) r := by
          simpa only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using hasDerivAt_pow (n+1) r
        have hD := (hExp.mul hPow).div_const (((n+1).factorial:ℕ):ℝ)
        convert hD.congr_of_eventuallyEq hEq.symm using 1
        have hPred : ((n+1:ℕ):ℤ)-1 = (n:ℤ) := by omega
        rw [hPred,oyPoissonAtom_real_formula hr.le,oyPoissonAtom_real_formula hr.le,Nat.factorial_succ]
        have hF : ((n.factorial:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        field_simp [hF]
        ring

/-- On a strictly positive intensity interval, the Poisson atom is
Lipschitz with the reciprocal intensity scale. -/
theorem exists_oyPoissonAtom_intensity_sub_le_inv :
    ∃ C : ℝ, 0 < C ∧ ∀ {a r s : ℝ}, 0 < a → a ≤ r → a ≤ s → ∀ j : ℤ,
      |oyPoissonAtom r.toNNReal j-oyPoissonAtom s.toNNReal j| ≤ (C/a)*|r-s| := by
  obtain ⟨C,hC,h⟩ := exists_oyPoissonAtom_sub_le_inv
  refine ⟨C,hC,?_⟩
  suffices hAux : ∀ {a r s : ℝ}, 0 < a → a ≤ r → r ≤ s → ∀ j : ℤ,
      |oyPoissonAtom s.toNNReal j-oyPoissonAtom r.toNNReal j| ≤ (C/a)*(s-r) by
    intro a r s ha hr hs j
    rcases le_total r s with hle | hle
    · rw [abs_sub_comm (oyPoissonAtom r.toNNReal j),abs_of_nonpos (sub_nonpos.mpr hle),neg_sub]
      exact hAux ha hr hle j
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hAux ha hs hle j
  intro a r s ha hr hrs j
  let F (u : ℝ) := oyPoissonAtom u.toNNReal j
  let D (u : ℝ) := oyPoissonAtom u.toNNReal (j-1)-oyPoissonAtom u.toNNReal j
  have hDer (u : ℝ) (hu : u ∈ Icc r s) : HasDerivWithinAt F (D u) (Icc r s) u :=
    (hasDerivAt_oyPoissonAtom_intensity (ha.trans_le (hr.trans hu.1)) j).hasDerivWithinAt
  have hBound (u : ℝ) (hu : u ∈ Ico r s) : ‖D u‖ ≤ C/a := by
    have hu₀ := ha.trans_le (hr.trans hu.1)
    have ho := h u.toNNReal (Real.toNNReal_pos.mpr hu₀) (j-1) j
    have hShift : |(((j-1:ℤ):ℝ))-(j:ℝ)| = 1 := by push_cast; ring_nf; norm_num
    rw [hShift,mul_one,Real.coe_toNNReal _ hu₀.le] at ho
    rw [Real.norm_eq_abs]
    exact ho.trans (div_le_div_of_nonneg_left hC.le ha (hr.trans hu.1))
  have hEnd := norm_image_sub_le_of_norm_deriv_le_segment' hDer hBound s ⟨hrs,le_rfl⟩
  simpa only [Real.norm_eq_abs,F] using hEnd

/-- After multiplying the atom by √N, a time difference of order 1/√N
has an order-one effect, uniformly in the integer displacement. -/
theorem exists_diffusivePoissonAtom_duration_sub_le_inv :
    ∃ C : ℝ, 0 < C ∧ ∀ {N δ d d' : ℝ}, 0 < N → 0 < δ → δ ≤ d → δ ≤ d' →
      ∀ j : ℤ,
        |√N*oyPoissonAtom (N*d).toNNReal j-√N*oyPoissonAtom (N*d').toNNReal j| ≤
          (C/δ)*(√N*|d-d'|) := by
  obtain ⟨C,hC,h⟩ := exists_oyPoissonAtom_intensity_sub_le_inv
  refine ⟨C,hC,?_⟩
  intro N δ d d' hN hδ hd hd' j
  rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg N)]
  refine (mul_le_mul_of_nonneg_left
    (h (mul_pos hN hδ) (mul_le_mul_of_nonneg_left hd hN.le) (mul_le_mul_of_nonneg_left hd' hN.le) j)
    (sqrt_nonneg N)).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos hN]
  field_simp [hN.ne',hδ.ne']

end HalfSpaceKPZ.Polymer
