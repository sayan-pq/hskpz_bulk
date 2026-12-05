module

public import HalfSpaceKPZ.Polymer.ACQGammaContourBounds
public import HalfSpaceKPZ.Polymer.CircleResidueInterpolation

/-! # Summing the finite Mellin contour residues at the row nodes -/

public section

open Finset Real Complex MeasureTheory Metric

namespace HalfSpaceKPZ.Polymer

/-- The analytic factor after removing the first reciprocal-Gamma zero
at each row node. -/
@[expose] noncomputable def logGammaRegularFactor {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (v : ℂ) : ℂ :=
  Complex.exp ((Real.log r:ℂ)*v)*(∏ j, Complex.Gamma ((ν j:ℂ)-v))*
    ∏ j, (Complex.Gamma (v-(α j:ℂ)+1))⁻¹

/-- The Mellin factor is the product of the row-node polynomial and the
regular factor. -/
theorem logGammaMellinFactor_eq_nodal_mul {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (v : ℂ) :
    logGammaMellinFactor α ν r v = (∏ j, (v-(α j:ℂ)))*logGammaRegularFactor α ν r v := by
  unfold logGammaMellinFactor logGammaRegularFactor
  have h (j : Fin d) := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (v-(α j:ℂ))
  rw [show (∏ j, (Complex.Gamma (v-(α j:ℂ)))⁻¹) =
    ∏ j, (v-(α j:ℂ))*(Complex.Gamma (v-(α j:ℂ)+1))⁻¹ from prod_congr rfl fun j _ ↦ h j,
    prod_mul_distrib]
  ring

/-- The value of the nonvanishing analytic factor times the other
linear factors gives the exact normalized residue profile. -/
theorem logGammaRegularFactor_mul_node_product {d : ℕ} (α ν : Fin d → ℝ) (r : ℝ) (i : Fin d) :
    logGammaRegularFactor α ν r (α i:ℂ) * (∏ j ∈ univ.erase i, ((α i:ℂ)-(α j:ℂ))) =
      logGammaResidueProfile α ν r i (α i:ℂ) := by
  unfold logGammaRegularFactor logGammaResidueProfile
  rw [← prod_erase_mul univ (fun j ↦ (Complex.Gamma ((α i:ℂ)-(α j:ℂ)+1))⁻¹) (mem_univ i),
    sub_self,zero_add,Complex.Gamma_one,inv_one,mul_one,add_sub_cancel_right,Complex.Gamma_one,one_mul]
  rw [mul_assoc,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((α i:ℂ)-(α j:ℂ))]
  ac_rfl

private theorem differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro m hm
  have h := congrArg Complex.re hm
  simp only [Complex.neg_re,Complex.natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem regularFactor_ne_zero_and_differentiableAt {d : ℕ} (α ν : Fin d → ℝ)
    (r : ℝ) (v : ℂ) (hν : ∀ j, v.re < ν j) (hα : ∀ j, α j-1 < v.re) :
    logGammaRegularFactor α ν r v ≠ 0 ∧ DifferentiableAt ℂ (logGammaRegularFactor α ν r) v := by
  have hν' (j : Fin d) : 0 < ((ν j:ℂ)-v).re := by simpa only [Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr (hν j)
  have hα' (j : Fin d) : 0 < (v-(α j:ℂ)+1).re := by
    simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.one_re]
    linarith [hα j]
  have hG (j : Fin d) : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma ((ν j:ℂ)-z)) v :=
    (differentiableAt_Gamma_of_re_pos (hν' j)).comp v (by fun_prop)
  have hA (j : Fin d) : DifferentiableAt ℂ (fun z : ℂ ↦ (Complex.Gamma (z-(α j:ℂ)+1))⁻¹) v :=
    Complex.differentiable_one_div_Gamma.differentiableAt.comp v (by fun_prop)
  unfold logGammaRegularFactor
  refine ⟨mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (prod_ne_zero_iff.mpr fun j _ ↦ Complex.Gamma_ne_zero_of_re_pos (hν' j)))
    (prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (hα' j))),?_⟩
  fun_prop

/-- On the contour strip below the numerator Gamma poles the Mellin
factor is differentiable. -/
theorem differentiableAt_logGammaMellinFactor_of_strip {d : ℕ} (α ν : Fin d → ℝ)
    (r : ℝ) (v : ℂ) (hν : ∀ j, v.re < ν j) (hα : ∀ j, α j-1 < v.re) :
    DifferentiableAt ℂ (logGammaMellinFactor α ν r) v := by
  simp_rw [show logGammaMellinFactor α ν r = fun z ↦
    (∏ j, (z-(α j:ℂ)))*logGammaRegularFactor α ν r z from
      funext (logGammaMellinFactor_eq_nodal_mul α ν r)]
  exact (show DifferentiableAt ℂ (fun z : ℂ ↦ ∏ j, (z-(α j:ℂ))) v by fun_prop).mul
    (regularFactor_ne_zero_and_differentiableAt α ν r v hν hα).2

/-- The Mellin factor is nonzero on this strip away from its row nodes. -/
theorem logGammaMellinFactor_ne_zero_of_strip {d : ℕ} (α ν : Fin d → ℝ)
    (r : ℝ) (v : ℂ) (hν : ∀ j, v.re < ν j) (hα : ∀ j, α j-1 < v.re)
    (hnode : ∀ j, v ≠ (α j:ℂ)) : logGammaMellinFactor α ν r v ≠ 0 := by
  rw [logGammaMellinFactor_eq_nodal_mul]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hnode i))
    (regularFactor_ne_zero_and_differentiableAt α ν r v hν hα).1

/-- The Mellin integrand in the closed contour after separating the two
one-contour factors. -/
@[expose] noncomputable def logGammaContourPair {d : ℕ} (α ν : Fin d → ℝ)
    (r : ℝ) (w w' v : ℂ) : ℂ :=
  ((π:ℂ)/Complex.sin ((π:ℂ)*(v-w)))*logGammaMellinFactor α ν r w /
    (logGammaMellinFactor α ν r v*(w'-v))

/-- The contour pairing is a finite sum over its simple real row nodes. -/
theorem circleIntegral_logGammaContourPair {n : ℕ} (α ν : Fin (n+1) → ℝ) (r : ℝ)
    (hαinj : Function.Injective α) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hNode : ∀ j, (α j:ℂ) ∈ ball c R) (w w' : ℂ)
    (hν : ∀ v ∈ closedBall c R, ∀ j, v.re < ν j)
    (hα : ∀ v ∈ closedBall c R, ∀ j, α j-1 < v.re)
    (hW : ∀ v ∈ closedBall c R, v.re < w.re ∧ w.re < v.re+1)
    (hW' : ∀ v ∈ closedBall c R, v.re < w'.re) :
    (2*(π:ℂ)*Complex.I)⁻¹ * (∮ v in C(c,R), logGammaContourPair α ν r w w' v) =
      ∑ i, ((π:ℂ)/Complex.sin ((π:ℂ)*((α i:ℂ)-w)))*logGammaMellinFactor α ν r w /
        (logGammaResidueProfile α ν r i (α i:ℂ)*(w'-(α i:ℂ))) := by
  let H (v : ℂ) := ((π:ℂ)/Complex.sin ((π:ℂ)*(v-w)))*logGammaMellinFactor α ν r w /
    (logGammaRegularFactor α ν r v*(w'-v))
  have hD : DifferentiableOn ℂ H (closedBall c R) := by
    intro v hv
    have hn : (v-w).re < 0 := by simp only [Complex.sub_re]; linarith [(hW v hv).1]
    have hl : -1 < (v-w).re := by simp only [Complex.sub_re]; linarith [(hW v hv).2]
    have hz : v-w ≠ 0 := by intro h; rw [h,Complex.zero_re] at hn; exact (lt_irrefl _ hn)
    have hS := complex_sin_pi_mul_ne_zero_of_strip hl (hn.trans one_pos) hz
    have hN := regularFactor_ne_zero_and_differentiableAt α ν r v (hν v hv) (hα v hv)
    have hWn : w'-v ≠ 0 := by
      intro h
      have he := congrArg Complex.re h
      simp only [Complex.sub_re,Complex.zero_re] at he
      linarith [hW' v hv]
    have h₁ : DifferentiableAt ℂ (fun v : ℂ ↦ (π:ℂ)/Complex.sin ((π:ℂ)*(v-w))) v :=
      (differentiableAt_const _).div (by fun_prop) hS
    have h₂ : DifferentiableAt ℂ (fun v : ℂ ↦ logGammaRegularFactor α ν r v*(w'-v)) v :=
      hN.2.mul (by fun_prop)
    unfold H
    exact ((h₁.mul (differentiableAt_const _)).div h₂ (mul_ne_zero hN.1 hWn)).differentiableWithinAt
  have he (v : ℂ) : logGammaContourPair α ν r w w' v =
      H v/(∏ i, (v-(α i:ℂ))) := by
    unfold logGammaContourPair H
    rw [logGammaMellinFactor_eq_nodal_mul α ν r v]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  simp_rw [he]
  rw [circleIntegral_div_nodal (fun i ↦ (α i:ℂ)) (Complex.ofReal_injective.comp hαinj) hR hNode
    ((hD.mono closure_ball_subset_closedBall).diffContOnCl)]
  apply sum_congr rfl
  intro i _
  unfold H
  rw [div_div]
  congr 1
  rw [← logGammaRegularFactor_mul_node_product]
  ac_rfl

end HalfSpaceKPZ.Polymer
