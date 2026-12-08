import AggarwalHuang.HeatMomentPencil
import AggarwalHuang.MatrixLeadingBorder

/-!
# The sign of a moment determinant at a root of its leading pencil
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory Polynomial
open SixVertexJams.Dyson

noncomputable section

private def finVectorPolynomial {n : ℕ} (v : Fin n → ℝ) : Polynomial ℝ :=
  ∑ i, Polynomial.monomial i.val (v i)

private theorem eval_finVectorPolynomial {n : ℕ} (v : Fin n → ℝ) (z : ℝ) :
    (finVectorPolynomial v).eval z = ∑ i, v i*z^i.val := by
  simp only [finVectorPolynomial,eval_finsetSum,eval_monomial]

private theorem monic_finVectorPolynomial {m : ℕ} {v : Fin (m+1) → ℝ} (hv : v (Fin.last m)=1) :
    (finVectorPolynomial v).Monic ∧ (finVectorPolynomial v).natDegree < m+1 := by
  let p := finVectorPolynomial v
  have hCoeff (i : Fin (m+1)) : p.coeff i = v i := by
    simp only [p,finVectorPolynomial,finsetSum_coeff,coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have h : j.val ≠ i.val := fun h => hj (Fin.ext h)
      simp [h]
    · simp
  have hC : p.coeff m=1 := by simpa only [Fin.val_last,hv] using hCoeff (Fin.last m)
  have hp : p ≠ 0 := by intro h; rw [h,coeff_zero] at hC; exact zero_ne_one hC
  have hD : p.natDegree < m+1 := by
    apply (Polynomial.natDegree_lt_iff_degree_lt hp).2
    apply (Polynomial.degree_lt_iff_coeff_zero _ _).2
    intro j hj
    simp only [p,finVectorPolynomial,finsetSum_coeff,coeff_monomial]
    apply Finset.sum_eq_zero
    intro i _
    have h : i.val ≠ j := (lt_of_lt_of_le i.isLt hj).ne
    simp [h]
  have hdeg : p.natDegree=m := le_antisymm (by omega)
    (le_natDegree_of_ne_zero (by simpa only [hC] using (one_ne_zero : (1:ℝ) ≠ 0)))
  exact ⟨by rw [Monic,leadingCoeff,hdeg,hC],hD⟩

private theorem integral_heat_mul_finVectorPolynomial {m : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin (m+2) → ℝ) (s lam : ℝ) (v : Fin (m+1) → ℝ) (i : Fin (m+2)) :
    (∫ z, heatDensity t (z-x i)*
      (heatHalflinePencilWeight s lam z*(finVectorPolynomial v).eval z)) =
      ∑ j, heatHalflineMomentMatrix t x s lam i j.castSucc*v j := by
  have he (z : ℝ) :
      heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*(finVectorPolynomial v).eval z) =
        ∑ j, (heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*z^j.val))*v j := by
    rw [eval_finVectorPolynomial,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (integrable_heatDensity_mul_tilted_pow ht _ _ _ _).mul_const _)]
  simp only [integral_mul_const,heatHalflineMomentMatrix,Matrix.of_apply,Fin.coe_castSucc]

private theorem integral_heatLinearCombination_mul_tilted_pow {m : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin (m+2) → ℝ) (s lam : ℝ) (u : Fin (m+1) → ℝ) (j : Fin (m+2)) :
    (∫ z, heatLinearCombination t (x ∘ Fin.castSucc) u z*
      (heatHalflinePencilWeight s lam z*z^j.val)) =
      ∑ i, u i*heatHalflineMomentMatrix t x s lam i.castSucc j := by
  have he (z : ℝ) :
      heatLinearCombination t (x ∘ Fin.castSucc) u z*(heatHalflinePencilWeight s lam z*z^j.val) =
        ∑ i, u i*(heatDensity t (z-x i.castSucc)*(heatHalflinePencilWeight s lam z*z^j.val)) := by
    rw [heatLinearCombination,Finset.sum_mul]
    simp only [Function.comp_apply,mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (integrable_heatDensity_mul_tilted_pow ht _ _ _ _).const_mul _)]
  simp only [integral_const_mul,heatHalflineMomentMatrix,Matrix.of_apply]

/-- At an interior root of the leading pencil, the next determinant is
the preceding determinant multiplied by a strictly negative number. -/
theorem eval_heatHalflineMomentPolynomial_border {m : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin (m+2) → ℝ} (hx : StrictMono x) (s lam : ℝ)
    (hLam : lam ∈ Ioo (0:ℝ) 1)
    (hZ : (heatHalflineMomentPolynomial t (x ∘ Fin.castSucc) s).eval lam=0)
    (hNe : (heatHalflineMomentPolynomial t (x ∘ Fin.castSucc ∘ Fin.castSucc) s).eval lam ≠ 0) :
    ∃ c > 0, (heatHalflineMomentPolynomial t x s).eval lam =
      -c*(heatHalflineMomentPolynomial t (x ∘ Fin.castSucc ∘ Fin.castSucc) s).eval lam := by
  let A := heatHalflineMomentMatrix t x s lam
  let M := A.submatrix Fin.castSucc Fin.castSucc
  have hx₁ := hx.comp Fin.strictMono_castSucc
  have hx₂ := hx₁.comp Fin.strictMono_castSucc
  have hM : M.det=0 := (eval_heatHalflineMomentPolynomial ht hx₁ s lam).symm.trans hZ
  have hA : (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
    intro h
    exact hNe ((eval_heatHalflineMomentPolynomial ht hx₂ s lam).trans h)
  obtain ⟨u,hu,huZ⟩ := exists_last_one_vecMul_zero hM hA
  obtain ⟨v,hv,hvZ⟩ := exists_last_one_mulVec_zero hM hA
  let p := finVectorPolynomial v
  obtain ⟨hp,hpDeg⟩ := monic_finVectorPolynomial hv
  have hRight (i : Fin (m+1)) :
      (∫ z, heatDensity t (z-x i.castSucc)*(heatHalflinePencilWeight s lam z*p.eval z))=0 := by
    rw [integral_heat_mul_finVectorPolynomial ht]
    exact congrFun hvZ i
  have hR := heatHalflinePencil_rightBorder_pos ht hx hp hpDeg s lam
    (fun i => integrable_heatDensity_mul_tilted_eval ht _ _ _ _) hRight
  rw [integral_heat_mul_finVectorPolynomial ht] at hR
  have hLeftPow (j : Fin (m+1)) :
      (∫ z, heatLinearCombination t (x ∘ Fin.castSucc) u z*
        (heatHalflinePencilWeight s lam z*z^j.val))=0 := by
    rw [← show (j.castSucc:ℕ)=j.val from rfl,integral_heatLinearCombination_mul_tilted_pow ht]
    exact congrFun huZ j
  have hLInt : ∀ p : Polynomial ℝ, Integrable
      (fun z => heatLinearCombination t (x ∘ Fin.castSucc) u z*(heatHalflinePencilWeight s lam z*p.eval z))
      volume := fun p => integrable_heatLinearCombination_mul_tilted_eval ht _ _ _ _ p
  have hLeft (q : Polynomial ℝ) (hD : q.natDegree < m+1) :
      (∫ z, heatLinearCombination t (x ∘ Fin.castSucc) u z*(heatHalflinePencilWeight s lam z*q.eval z))=0 := by
    let f := heatLinearCombination t (x ∘ Fin.castSucc) u
    let w := heatHalflinePencilWeight s lam
    have he (z : ℝ) : f z*(w z*q.eval z) =
        ∑ j : Fin (m+1), q.coeff j*(f z*(w z*z^j.val)) := by
      rw [eval_eq_sum_range' hD,← Fin.sum_univ_eq_sum_range (fun j => q.coeff j*z^j),
        Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    change (∫ z, f z*(w z*q.eval z))=0
    simp_rw [he]
    rw [integral_finsetSum _ (fun j _ => (show Integrable (fun z => f z*(w z*z^j.val)) volume from
      by
        have hX := hLInt (X^j.val)
        simp_rw [eval_pow,eval_X] at hX
        exact hX).const_mul _)]
    simp only [integral_const_mul,f,w,hLeftPow,mul_zero,Finset.sum_const_zero]
  have hL := heatHalflinePencil_leftBorder_pos ht hx₁ hu s lam hLam hLInt hLeft
  change 0 < ∫ z, heatLinearCombination t (x ∘ Fin.castSucc) u z*
    (heatHalflinePencilWeight s lam z*z^(Fin.last (m+1)).val) at hL
  rw [integral_heatLinearCombination_mul_tilted_pow ht] at hL
  refine ⟨_,mul_pos hL hR,?_⟩
  have hEvalLower : (heatHalflineMomentPolynomial t (x ∘ Fin.castSucc ∘ Fin.castSucc) s).eval lam =
      (A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det :=
    eval_heatHalflineMomentPolynomial ht hx₂ s lam
  rw [eval_heatHalflineMomentPolynomial ht hx,hEvalLower]
  change A.det = -( (∑ i : Fin (m+1), u i*A i.castSucc (Fin.last (m+1)))*
    (∑ i : Fin (m+1), A (Fin.last (m+1)) i.castSucc*v i))*
      ((A.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det)
  rw [det_eq_neg_leading_det_mul_borders A u v hu hv huZ hvZ]
  ring

end
end AggarwalHuang
