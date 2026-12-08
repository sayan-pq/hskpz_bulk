import AggarwalHuang.GaussianPairPencilBorder
import AggarwalHuang.HeatMomentPencil
import SixVertexJams.KarlinMcGregorSemigroup

/-!
# Half-line moment pencils for two strictly ordered Gaussian families
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory Polynomial
open SixVertexJams.Dyson

noncomputable section

theorem heatDensity_sub_symm (t a b : ℝ) : heatDensity t (a-b)=heatDensity t (b-a) := by
  unfold heatDensity
  rw [show (a-b)^2=(b-a)^2 by ring]

theorem integrable_heatPair {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (a b : ℝ) :
    Integrable (fun z => heatDensity t (z-a)*heatDensity u (z-b)) volume := by
  simpa only [heatDensity_sub_symm u b] using integrable_heatDensity_mul t u a b ht hu

theorem integrable_heatPair_pencil {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (a b s lam : ℝ) :
    Integrable (fun z => heatDensity t (z-a)*(heatHalflinePencilWeight s lam z*heatDensity u (z-b))) volume := by
  let f := fun z => heatDensity t (z-a)*heatDensity u (z-b)
  have hf := integrable_heatPair ht hu a b
  have hEq : (fun z => heatDensity t (z-a)*(heatHalflinePencilWeight s lam z*heatDensity u (z-b))) =
      (Ioi s).indicator f-lam • f := by
    funext z
    by_cases hz : s < z <;> simp [f,heatHalflinePencilWeight,hz,show z ∈ Ioi s ↔ s < z from Iff.rfl] <;> ring
  rw [hEq]
  exact (hf.indicator measurableSet_Ioi).sub (hf.const_mul lam)

theorem integrable_heatPair_pencil_combination {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (a : ℝ) (y c : Fin n → ℝ) (s lam : ℝ) :
    Integrable (fun z => heatDensity t (z-a)*
      (heatHalflinePencilWeight s lam z*heatLinearCombination u y c z)) volume := by
  have hEq : (fun z => heatDensity t (z-a)*(heatHalflinePencilWeight s lam z*heatLinearCombination u y c z)) =
      fun z => ∑ j, c j*(heatDensity t (z-a)*(heatHalflinePencilWeight s lam z*heatDensity u (z-y j))) := by
    funext z
    rw [heatLinearCombination,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hEq]
  exact integrable_finsetSum _ fun j _ => (integrable_heatPair_pencil ht hu a (y j) s lam).const_mul _

def heatPairPencilMatrix {n : ℕ} (t u : ℝ) (x y : Fin n → ℝ) (s lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ z,heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*heatDensity u (z-y j))

theorem heatPairPencilMatrix_prefix {n : ℕ} (t u : ℝ) (x y : Fin (n+1) → ℝ) (s lam : ℝ) :
    (heatPairPencilMatrix t u x y s lam).submatrix Fin.castSucc Fin.castSucc=
      heatPairPencilMatrix t u (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) s lam := rfl

theorem heatPairPencilMatrix_affine {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (x y : Fin n → ℝ) (s lam : ℝ) :
    heatPairPencilMatrix t u x y s lam=heatPairPencilMatrix t u x y s 0-lam • heatMatrix (t+u) x y := by
  ext i j
  have hEq (z : ℝ) : heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*heatDensity u (z-y j)) =
      heatDensity t (z-x i)*(heatHalflinePencilWeight s 0 z*heatDensity u (z-y j))-
      lam*(heatDensity t (z-x i)*heatDensity u (z-y j)) := by unfold heatHalflinePencilWeight; ring
  simp only [heatPairPencilMatrix,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [hEq]
  rw [integral_sub (integrable_heatPair_pencil ht hu _ _ _ 0) ((integrable_heatPair ht hu _ _).const_mul lam),integral_const_mul]
  congr 2
  change _ = heatDensity (t + u) (y j - x i)
  simpa only [heatDensity_sub_symm u (y j)] using integral_heatDensity_mul t u (x i) (y j) ht hu

def heatPairCountCompression {n : ℕ} (t u : ℝ) (x y : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  heatPairPencilMatrix t u x y s 0*(heatMatrix (t+u) x y)⁻¹

def heatPairPencilPolynomial {n : ℕ} (t u : ℝ) (x y : Fin n → ℝ) (s : ℝ) : Polynomial ℝ :=
  C ((-1:ℝ)^n*(heatMatrix (t+u) x y).det)*(heatPairCountCompression t u x y s).charpoly

theorem eval_heatPairPencilPolynomial {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s lam : ℝ) :
    (heatPairPencilPolynomial t u x y s).eval lam=(heatPairPencilMatrix t u x y s lam).det := by
  let M := heatMatrix (t+u) x y
  let D := heatPairCountCompression t u x y s
  have hMpos : 0 < M.det := by
    rw [det_heatMatrix_eq_vandermonde (add_pos ht hu).ne']
    exact mul_pos (mul_pos (det_vandermonde_pos hx) (det_vandermonde_pos hy))
      (normalizedHeatKernel_pos_of_strictMono (add_pos ht hu) x y hx hy)
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hMpos.ne'
  have hD : D*M=heatPairPencilMatrix t u x y s 0 := by
    unfold D heatPairCountCompression
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hM,mul_one]
  have hR : (D-Matrix.scalar _ lam)*M=heatPairPencilMatrix t u x y s lam := by
    rw [sub_mul,Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul,hD,heatPairPencilMatrix_affine ht hu x y s lam]
  rw [heatPairPencilPolynomial,eval_mul,eval_C,Matrix.eval_charpoly,← hR,Matrix.det_mul,
    ← neg_sub,Matrix.det_neg,Fintype.card_fin]
  have hSign : (-1:ℝ)^n*(-1:ℝ)^n=1 := by rw [← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow]
  change (-1:ℝ)^n*M.det*((-1:ℝ)^n*(D-Matrix.scalar _ lam).det)=_
  rw [mul_assoc,mul_left_comm M.det,← mul_assoc,hSign,one_mul,mul_comm]

theorem natDegree_heatPairPencilPolynomial_le {n : ℕ} (t u : ℝ) (x y : Fin n → ℝ) (s : ℝ) :
    (heatPairPencilPolynomial t u x y s).natDegree ≤ n := by
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])

end
end AggarwalHuang
