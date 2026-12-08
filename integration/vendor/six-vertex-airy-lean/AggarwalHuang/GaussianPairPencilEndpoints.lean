import AggarwalHuang.GaussianPairPencilOutside
import AggarwalHuang.HeatMomentPencilEndpoints

namespace AggarwalHuang

open Matrix Set Polynomial
open SixVertexJams.Dyson

noncomputable section

theorem heatPairCountCompression_real_root {m : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin (m+1) → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s lam : ℝ)
    (hRoot : (heatPairCountCompression t u x y s).charpoly.IsRoot lam) : lam ∈ Ioo (0:ℝ) 1 := by
  change (heatPairCountCompression t u x y s).charpoly.eval lam=0 at hRoot
  apply heatPairPencil_singular_parameter_in_unit ht hu hx hy s lam
  rw [← eval_heatPairPencilPolynomial ht hu hx hy]
  simp only [heatPairPencilPolynomial,eval_mul,eval_C,hRoot,mul_zero]

theorem heatPairPencilPolynomial_endpoints {m : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin (m+1) → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s : ℝ) :
    0 < (heatPairPencilPolynomial t u x y s).eval 0 ∧
      0 < (-1:ℝ)^(m+1)*(heatPairPencilPolynomial t u x y s).eval 1 := by
  let n := m+1
  let M := heatMatrix (t+u) x y
  let D := heatPairCountCompression t u x y s
  have hM : 0 < M.det := by
    rw [det_heatMatrix_eq_vandermonde (add_pos ht hu).ne']
    exact mul_pos (mul_pos (det_vandermonde_pos hx) (det_vandermonde_pos hy))
      (normalizedHeatKernel_pos_of_strictMono (add_pos ht hu) x y hx hy)
  have hD := det_and_det_one_sub_pos_of_real_roots D
    (fun a ha => heatPairCountCompression_real_root ht hu hx hy s a ha)
  constructor
  · rw [heatPairPencilPolynomial,eval_mul,eval_C,Matrix.eval_charpoly]
    change 0 < (-1:ℝ)^n*M.det*(Matrix.scalar _ (0:ℝ)-D).det
    rw [map_zero,zero_sub,Matrix.det_neg,Fintype.card_fin]
    rw [mul_assoc,mul_left_comm M.det,← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
    exact mul_pos hM hD.1
  · rw [heatPairPencilPolynomial,eval_mul,eval_C,Matrix.eval_charpoly]
    change 0 < (-1:ℝ)^n*((-1:ℝ)^n*M.det*(Matrix.scalar _ (1:ℝ)-D).det)
    rw [map_one,← mul_assoc,← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
    exact mul_pos hM hD.2

end
end AggarwalHuang
