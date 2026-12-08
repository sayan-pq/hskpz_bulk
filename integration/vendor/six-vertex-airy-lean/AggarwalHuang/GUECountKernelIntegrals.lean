import AggarwalHuang.GUECountConcentration

/-!
# The two Hermite kernel integrals used for GUE rigidity
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory Matrix

noncomputable section

theorem one_sub_gueCountGram_apply (n : ℕ) (s : ℝ) (i j : Fin n) :
    (1-gueCountGram n s) i j =
      ∫ y in Iic s, gaussianHermite i.val y * gaussianHermite j.val y ∂gaussianReal 0 1 := by
  apply sub_eq_of_eq_add
  have h := integral_add_compl (measurableSet_Ioi (a := s)) (integrable_gaussianHermite_mul i.val j.val)
  rw [compl_Ioi,integral_gaussianHermite_mul] at h
  change (if i = j then (1 : ℝ) else 0) =
    (∫ x in Iic s, gaussianHermite i.val x * gaussianHermite j.val x ∂gaussianReal 0 1) +
    (∫ x in Ioi s, gaussianHermite i.val x * gaussianHermite j.val x ∂gaussianReal 0 1)
  simpa only [Fin.ext_iff, add_comm] using h.symm

theorem gueCountGram_trace_eq_integralKernel_diag (n : ℕ) (s : ℝ) :
    (gueCountGram n s).trace = ∫ x in Ioi s, gaussianHermiteKernel n x x ∂gaussianReal 0 1 := by
  unfold Matrix.trace gaussianHermiteKernel
  rw [integral_finsetSum _ (fun i _ => (integrable_gaussianHermite_mul i.val i.val).restrict)]
  rfl

private theorem integral_gaussianHermiteKernel_sq_right (n : ℕ) (s x : ℝ) :
    (∫ y in Iic s, (gaussianHermiteKernel n x y)^2 ∂gaussianReal 0 1) =
      ∑ i : Fin n, ∑ j : Fin n, gaussianHermite i.val x * gaussianHermite j.val x *
        (1-gueCountGram n s) j i := by
  let F (i j : Fin n) (y : ℝ) := (gaussianHermite i.val x * gaussianHermite j.val x) *
    (gaussianHermite j.val y * gaussianHermite i.val y)
  have hF (i j : Fin n) : IntegrableOn (F i j) (Iic s) (gaussianReal 0 1) :=
    ((integrable_gaussianHermite_mul j.val i.val).const_mul _).restrict
  have hSq (y : ℝ) : (gaussianHermiteKernel n x y)^2 = ∑ i : Fin n, ∑ j : Fin n, F i j y := by
    unfold gaussianHermiteKernel
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    ring
  simp_rw [hSq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hF i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hF i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_sub_gueCountGram_apply]
  exact integral_const_mul _ _

/-- Variance of the Hermite half-line count as the mass of the kernel
square across the threshold. -/
theorem gueCountVarianceProxy_eq_crossKernel (n : ℕ) (s : ℝ) :
    gueCountVarianceProxy n s =
      ∫ x in Ioi s, (∫ y in Iic s, (gaussianHermiteKernel n x y)^2 ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  have hT : gueCountVarianceProxy n s = (gueCountGram n s * (1-gueCountGram n s)).trace := by
    rw [mul_sub,mul_one,Matrix.trace_sub]
    rfl
  rw [hT,Matrix.trace]
  simp_rw [integral_gaussianHermiteKernel_sq_right]
  let F (i j : Fin n) (x : ℝ) := gaussianHermite i.val x * gaussianHermite j.val x *
    (1-gueCountGram n s) j i
  have hF (i j : Fin n) : IntegrableOn (F i j) (Ioi s) (gaussianReal 0 1) :=
    ((integrable_gaussianHermite_mul i.val j.val).mul_const _).restrict
  change _ = ∫ x in Ioi s, ∑ i : Fin n, ∑ j : Fin n, F i j x ∂gaussianReal 0 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hF i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hF i j)]
  change (gueCountGram n s * (1-gueCountGram n s)) i i = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [show F i j = (fun x => (gaussianHermite i.val x * gaussianHermite j.val x) *
      (1-gueCountGram n s) j i) from rfl,integral_mul_const]
  rfl

end
end AggarwalHuang
