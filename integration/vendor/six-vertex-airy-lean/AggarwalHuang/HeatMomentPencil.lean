import AggarwalHuang.HeatPencilRightBorder
import AggarwalHuang.HeatPencilLeftBorder
import AggarwalHuang.DeformedDysonCountRealRoots

/-!
# Half-line moment pencils in the monomial and dual bases
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory Polynomial ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson

noncomputable section

theorem integral_heatDensity_mul_pow {t : ℝ} (ht : 0 < t) (a : ℝ) (j : ℕ) :
    (∫ z, heatDensity t (z-a)*z^j) = ∫ z, z^j ∂gaussianReal a t.toNNReal := by
  have hV : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  rw [gaussianReal_of_var_ne_zero _ hV,integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF a t.toNNReal) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul,
    shiftedHeatDensity_eq_pdf ht.le]

theorem integrable_heatDensity_mul_pow {t : ℝ} (ht : 0 < t) (a : ℝ) (j : ℕ) :
    Integrable (fun z : ℝ => heatDensity t (z-a)*z^j) volume := by
  have hV : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have h := integrable_gaussianPower a t.toNNReal j
  rw [gaussianReal_of_var_ne_zero _ hV] at h
  have hI := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF a t.toNNReal) (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp h
  simpa only [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul,
    shiftedHeatDensity_eq_pdf ht.le] using hI

theorem integrable_heatDensity_mul_tilted_pow {t : ℝ} (ht : 0 < t) (a s lam : ℝ) (j : ℕ) :
    Integrable (fun z : ℝ => heatDensity t (z-a)*(heatHalflinePencilWeight s lam z*z^j)) volume := by
  let f (z : ℝ) := heatDensity t (z-a)*z^j
  have hf := integrable_heatDensity_mul_pow ht a j
  have hEq (z : ℝ) :
      heatDensity t (z-a)*(heatHalflinePencilWeight s lam z*z^j) =
        (Ioi s).indicator f z-lam*f z := by
    by_cases hz : z ∈ Ioi s
    · rw [indicator_of_mem hz]
      unfold heatHalflinePencilWeight f
      rw [if_pos (mem_Ioi.mp hz)]
      ring
    · rw [indicator_of_notMem hz]
      unfold heatHalflinePencilWeight f
      rw [if_neg (show ¬ s < z from hz)]
      ring
  simp_rw [hEq]
  exact (hf.indicator measurableSet_Ioi).sub (hf.const_mul _)

theorem integrable_heatDensity_mul_tilted_eval {t : ℝ} (ht : 0 < t)
    (a s lam : ℝ) (p : Polynomial ℝ) :
    Integrable (fun z : ℝ => heatDensity t (z-a)*(heatHalflinePencilWeight s lam z*p.eval z)) volume := by
  have he (z : ℝ) : heatDensity t (z-a)*(heatHalflinePencilWeight s lam z*p.eval z) =
      ∑ j ∈ p.support, p.coeff j*(heatDensity t (z-a)*(heatHalflinePencilWeight s lam z*z^j)) := by
    rw [eval_eq_sum,Polynomial.sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  exact integrable_finsetSum _ fun j _ => (integrable_heatDensity_mul_tilted_pow ht a s lam j).const_mul _

theorem integrable_heatLinearCombination_mul_tilted_eval {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x c : Fin n → ℝ) (s lam : ℝ) (p : Polynomial ℝ) :
    Integrable (fun z : ℝ => heatLinearCombination t x c z*(heatHalflinePencilWeight s lam z*p.eval z))
      volume := by
  have he (z : ℝ) : heatLinearCombination t x c z*(heatHalflinePencilWeight s lam z*p.eval z) =
      ∑ i, c i*(heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) := by
    rw [heatLinearCombination,Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ => (integrable_heatDensity_mul_tilted_eval ht _ _ _ _).const_mul _

/-- The moment pencil written with Gaussian translates and monomials. -/
def heatHalflineMomentMatrix {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (s lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ z, heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*z^j.val)

theorem heatHalflineMomentMatrix_prefix {n : ℕ} (t : ℝ) (x : Fin (n+1) → ℝ) (s lam : ℝ) :
    (heatHalflineMomentMatrix t x s lam).submatrix Fin.castSucc Fin.castSucc =
      heatHalflineMomentMatrix t (x ∘ Fin.castSucc) s lam := rfl

theorem heatHalflineMomentMatrix_affine {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (s lam : ℝ) :
    heatHalflineMomentMatrix t x s lam = heatHalflineMomentMatrix t x s 0 - lam • dysonMomentMatrix t x := by
  ext i j
  let f (z : ℝ) := heatDensity t (z-x i)*z^j.val
  have h (z : ℝ) : heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*z^j.val) =
      heatDensity t (z-x i)*(heatHalflinePencilWeight s 0 z*z^j.val)-lam*f z := by
    unfold heatHalflinePencilWeight f
    ring
  simp only [heatHalflineMomentMatrix,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [h]
  rw [integral_sub (integrable_heatDensity_mul_tilted_pow ht _ _ _ _)
    ((integrable_heatDensity_mul_pow ht _ _).const_mul _),integral_const_mul]
  congr 2
  exact integral_heatDensity_mul_pow ht _ _

theorem integrable_heatDensity_mul_pow_restrict {t : ℝ} (ht : 0 < t) (a s : ℝ) (j : ℕ) :
    Integrable (fun z : ℝ => heatDensity t (z-a)*z^j) (volume.restrict (Ioi s)) :=
  (integrable_heatDensity_mul_pow ht a j).restrict

theorem heatHalflineMomentMatrix_zero_apply {n : ℕ} (t : ℝ) (x : Fin n → ℝ)
    (s : ℝ) (i j : Fin n) :
    heatHalflineMomentMatrix t x s 0 i j = ∫ z in Ioi s, heatDensity t (z-x i)*z^j.val := by
  simp only [heatHalflineMomentMatrix,Matrix.of_apply]
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext z
  by_cases hz : z ∈ Ioi s
  · simp only [indicator_of_mem hz,heatHalflinePencilWeight,if_pos (mem_Ioi.mp hz),
      sub_zero,one_mul]
  · simp only [indicator_of_notMem hz,heatHalflinePencilWeight,if_neg (show ¬ s < z from hz),sub_zero,
      zero_mul,mul_zero]

theorem dysonCountCompression_eq_moment_mul_inverse {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) (s : ℝ) :
    dysonCountCompression t x s = heatHalflineMomentMatrix t x s 0*(dysonMomentMatrix t x)⁻¹ := by
  ext i j
  simp only [dysonCountCompression,Matrix.of_apply,dysonDualPolynomial,Finset.mul_sum,
    Matrix.mul_apply,← mul_assoc,heatHalflineMomentMatrix_zero_apply]
  rw [integral_finsetSum _ (fun k _ => ((integrable_heatDensity_mul_pow ht _ _).restrict).mul_const _)]
  simp only [integral_mul_const]

/-- The scalar polynomial whose evaluations are the actual moment
pencil determinants. -/
def heatHalflineMomentPolynomial {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (s : ℝ) : Polynomial ℝ :=
  C ((-1:ℝ)^n*(dysonMomentMatrix t x).det)*(dysonCountCompression t x s).charpoly

theorem eval_heatHalflineMomentPolynomial {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (s lam : ℝ) :
    (heatHalflineMomentPolynomial t x s).eval lam = (heatHalflineMomentMatrix t x s lam).det := by
  let M := dysonMomentMatrix t x
  let D := dysonCountCompression t x s
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rw [det_dysonMomentMatrix]; exact (det_vandermonde_pos hx).ne')
  have hD : D*M = heatHalflineMomentMatrix t x s 0 := by
    unfold D
    rw [dysonCountCompression_eq_moment_mul_inverse ht,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hM,mul_one]
  have hR : (D-Matrix.scalar _ lam)*M = heatHalflineMomentMatrix t x s lam := by
    rw [sub_mul,Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul,hD,heatHalflineMomentMatrix_affine ht x s lam]
  rw [heatHalflineMomentPolynomial,eval_mul,eval_C,Matrix.eval_charpoly,← hR,Matrix.det_mul,
    ← neg_sub,Matrix.det_neg, Fintype.card_fin]
  have hSign : (-1:ℝ)^n*(-1:ℝ)^n = 1 := by
    rw [← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow]
  change (-1:ℝ)^n*M.det*((-1:ℝ)^n*(D-Matrix.scalar _ lam).det) = _
  rw [mul_assoc,mul_left_comm M.det,← mul_assoc,hSign,one_mul,mul_comm]

theorem natDegree_heatHalflineMomentPolynomial_le {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (s : ℝ) :
    (heatHalflineMomentPolynomial t x s).natDegree ≤ n := by
  rw [heatHalflineMomentPolynomial]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])

end
end AggarwalHuang
