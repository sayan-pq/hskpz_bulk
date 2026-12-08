import AggarwalHuang.GaussianPairPencilMoments
import AggarwalHuang.MatrixLeadingBorder

/-!
# The determinant border recurrence for two Gaussian families
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory Polynomial
open SixVertexJams.Dyson

noncomputable section

private theorem pair_right_combination_integral {m : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (x y : Fin (m+2) → ℝ) (s lam : ℝ) (v : Fin (m+1) → ℝ) (i : Fin (m+2)) :
    (∫ z,heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*
      heatLinearCombination u (y ∘ Fin.castSucc) v z)) =
      ∑ j,heatPairPencilMatrix t u x y s lam i j.castSucc*v j := by
  have hEq (z : ℝ) : heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*
      heatLinearCombination u (y ∘ Fin.castSucc) v z) =
      ∑ j,(heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*heatDensity u (z-y j.castSucc)))*v j := by
    rw [heatLinearCombination,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Function.comp_apply]; ring
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun j _ => (integrable_heatPair_pencil ht hu _ _ _ _).mul_const _)]
  simp only [integral_mul_const,heatPairPencilMatrix,Matrix.of_apply]

set_option maxHeartbeats 700000 in
private theorem pair_left_combination_integral {m : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (x y : Fin (m+2) → ℝ) (s lam : ℝ) (v : Fin (m+1) → ℝ) (j : Fin (m+2)) :
    (∫ z,heatDensity u (z-y j)*(heatHalflinePencilWeight s lam z*
      heatLinearCombination t (x ∘ Fin.castSucc) v z)) =
      ∑ i,v i*heatPairPencilMatrix t u x y s lam i.castSucc j := by
  rw [pair_right_combination_integral hu ht y x s lam v j]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [heatPairPencilMatrix,Matrix.of_apply]
    ring

/-- At a root of the prefix pencil, the next determinant has the
opposite sign from the preceding determinant. -/
theorem eval_heatPairPencilPolynomial_border
    {m : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin (m+2) → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s lam : ℝ)
    (hLam : lam ∈ Ioo (0:ℝ) 1)
    (hZ : (heatPairPencilPolynomial t u (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) s).eval lam=0)
    (hNe : (heatPairPencilPolynomial t u (x ∘ Fin.castSucc ∘ Fin.castSucc)
      (y ∘ Fin.castSucc ∘ Fin.castSucc) s).eval lam ≠ 0) :
    ∃ c > 0,(heatPairPencilPolynomial t u x y s).eval lam =
      -c*(heatPairPencilPolynomial t u (x ∘ Fin.castSucc ∘ Fin.castSucc)
        (y ∘ Fin.castSucc ∘ Fin.castSucc) s).eval lam := by
  let A := heatPairPencilMatrix t u x y s lam
  let M := A.submatrix Fin.castSucc Fin.castSucc
  have hx₁ := hx.comp Fin.strictMono_castSucc
  have hy₁ := hy.comp Fin.strictMono_castSucc
  have hx₂ := hx₁.comp Fin.strictMono_castSucc
  have hy₂ := hy₁.comp Fin.strictMono_castSucc
  have hM : M.det=0 := (eval_heatPairPencilPolynomial ht hu hx₁ hy₁ s lam).symm.trans hZ
  have hA : (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
    intro h
    exact hNe ((eval_heatPairPencilPolynomial ht hu hx₂ hy₂ s lam).trans h)
  obtain ⟨v₁,hv₁,hv₁Z⟩ := exists_last_one_vecMul_zero hM hA
  obtain ⟨v₂,hv₂,hv₂Z⟩ := exists_last_one_mulVec_zero hM hA
  have hRight (i : Fin (m+1)) :
      (∫ z,heatDensity t (z-x i.castSucc)*(heatHalflinePencilWeight s lam z*
        heatLinearCombination u (y ∘ Fin.castSucc) v₂ z))=0 := by
    rw [pair_right_combination_integral ht hu]
    exact congrFun hv₂Z i
  have hR := heatPairPencil_rightBorder_pos ht hu hx hy₁ hv₂ s lam hLam
    (fun i => integrable_heatPair_pencil_combination ht hu _ _ _ _ _) hRight
  rw [pair_right_combination_integral ht hu] at hR
  have hLeft (j : Fin (m+1)) :
      (∫ z,heatDensity u (z-y j.castSucc)*(heatHalflinePencilWeight s lam z*
        heatLinearCombination t (x ∘ Fin.castSucc) v₁ z))=0 := by
    rw [pair_left_combination_integral ht hu]
    exact congrFun hv₁Z j
  have hL := heatPairPencil_rightBorder_pos hu ht hy hx₁ hv₁ s lam hLam
    (fun i => integrable_heatPair_pencil_combination hu ht _ _ _ _ _) hLeft
  rw [pair_left_combination_integral ht hu] at hL
  refine ⟨_,mul_pos hL hR,?_⟩
  have hEvalLower : (heatPairPencilPolynomial t u (x ∘ Fin.castSucc ∘ Fin.castSucc)
      (y ∘ Fin.castSucc ∘ Fin.castSucc) s).eval lam =
      (A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det :=
    eval_heatPairPencilPolynomial ht hu hx₂ hy₂ s lam
  rw [eval_heatPairPencilPolynomial ht hu hx hy,hEvalLower]
  change A.det = -((∑ i : Fin (m+1),v₁ i*A i.castSucc (Fin.last (m+1)))*
    (∑ i : Fin (m+1),A (Fin.last (m+1)) i.castSucc*v₂ i))*
    (A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det
  rw [det_eq_neg_leading_det_mul_borders A v₁ v₂ hv₁ hv₂ hv₁Z hv₂Z]
  ring

end
end AggarwalHuang
