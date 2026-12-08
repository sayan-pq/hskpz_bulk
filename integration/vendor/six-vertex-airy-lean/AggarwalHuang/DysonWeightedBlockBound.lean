import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# A deterministic bound for weighted Gaussian blocks

The rectangular norm estimates have an additive size bound in the
two block sizes. After summing against a test vector, this expression
reduces to two applications of Cauchy–Schwarz.
-/

namespace AggarwalHuang

open scoped BigOperators

noncomputable section

theorem norm_block_sum_le_of_weights {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (G : ι → ι → E) (w r v : ι → ℝ) {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i)
    (hV : ∑ i, (v i)^2 ≤ 1)
    (hG : ∀ i j, ‖G i j‖ ≤ C*(r i+r j+u)*w i*w j*v i*v j) :
    ‖∑ i, ∑ j, G i j‖ ≤ C*(2*Real.sqrt (∑ i, (w i)^2)*Real.sqrt (∑ i, (w i*r i)^2)+
      u*(∑ i, (w i)^2)) := by
  let A := ∑ i, w i*v i
  let B := ∑ i, (w i*r i)*v i
  let W := ∑ i, (w i)^2
  let R := ∑ i, (w i*r i)^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hv i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i) (hr i)) (hv i)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hV' : Real.sqrt (∑ i, (v i)^2) ≤ 1 := by simpa using Real.sqrt_le_sqrt hV
  have hAW : A ≤ Real.sqrt W := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ w v).trans ?_
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hV'
  have hBR : B ≤ Real.sqrt R := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => w i*r i) v).trans ?_
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hV'
  have hFact : (∑ i, ∑ j, C*(r i+r j+u)*w i*w j*v i*v j) = C*(2*A*B+u*A^2) := by
    simp_rw [show ∀ i j, C*(r i+r j+u)*w i*w j*v i*v j =
      C*(((w i*r i)*v i)*(w j*v j)+(w i*v i)*((w j*r j)*v j)+u*(w i*v i)*(w j*v j))
        from fun i j => by ring]
    simp only [← Finset.mul_sum,Finset.sum_add_distrib]
    simp only [A,B,← Finset.sum_mul]
    have h : (∑ i, u*(w i*v i)) = u*A := (Finset.mul_sum ..).symm
    rw [h]
    ring
  calc
    _ ≤ ∑ i, ∑ j, ‖G i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, C*(r i+r j+u)*w i*w j*v i*v j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hG i j
    _ = C*(2*A*B+u*A^2) := hFact
    _ ≤ C*(2*Real.sqrt W*Real.sqrt R+u*W) := by
      have hAB := mul_le_mul hAW hBR hB (Real.sqrt_nonneg W)
      have hAA := pow_le_pow_left₀ hA hAW 2
      rw [Real.sq_sqrt hW] at hAA
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hAB,mul_le_mul_of_nonneg_left hAA hu]) hC

theorem norm_block_sum_le_of_weightBudgets {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (G : ι → ι → E) (w r v : ι → ℝ) {C u η S : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hη : 0 < η)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i)
    (hV : ∑ i, (v i)^2 ≤ 1) (hW : ∑ i, (w i)^2 ≤ 2/η) (hR : ∑ i, (w i*r i)^2 ≤ 2*S)
    (hG : ∀ i j, ‖G i j‖ ≤ C*(r i+r j+u)*w i*w j*v i*v j) :
    ‖∑ i, ∑ j, G i j‖ ≤ C*(4*Real.sqrt (S/η)+2*u/η) := by
  refine (norm_block_sum_le_of_weights G w r v hC hu hw hr hv hV hG).trans ?_
  have h₁ := Real.sqrt_le_sqrt hW
  have h₂ := Real.sqrt_le_sqrt hR
  have h := mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSqrt : Real.sqrt (2/η)*Real.sqrt (2*S) = 2*Real.sqrt (S/η) := by
    rw [← Real.sqrt_mul (div_nonneg (by norm_num) hη.le),
      show (2:ℝ)/η*(2*S)=4*(S/η) by ring,Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]
    rw [show Real.sqrt 4 = (2:ℝ) by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  rw [hSqrt] at h
  have h' := mul_le_mul_of_nonneg_left hW hu
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ ≤ 4*Real.sqrt (S/η)+u*(2/η) := by nlinarith only [h,h']
    _ = _ := by ring

end
end AggarwalHuang
