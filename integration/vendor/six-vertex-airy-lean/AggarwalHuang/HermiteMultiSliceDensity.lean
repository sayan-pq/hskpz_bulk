import AggarwalHuang.HermiteTwoSliceDensity
import AggarwalHuang.EynardMehtaChain

/-!
# Exact ordered density of finitely many Dyson OU slices

The consecutive Dyson transitions telescope in their chamber
Vandermondes and time normalizations. The result is the full
extended Hermite determinant against the scalar Gaussian density.
-/

namespace AggarwalHuang

open Matrix SixVertexJams.Dyson

noncomputable section

def multiSliceHermiteMatrix {m n : ℕ} (t : Fin (m+1) → ℝ)
    (x : Fin (m+1) → Fin n → ℝ) : Matrix (Fin (m+1) × Fin n) (Fin (m+1) × Fin n) ℝ :=
  Matrix.of fun i j => extendedHermiteKernel n (t i.1) (x i.1 i.2) (t j.1) (x j.1 j.2)

private def hermiteTimeDiagonal (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun k => Real.exp ((k.val:ℝ)*t)

private theorem hermiteTimeDiagonal_sub (n : ℕ) (s t : ℝ) :
    hermiteTimeDiagonal n s * hermiteTimeDiagonal n (-t) = hermiteTimeDiagonal n (s-t) := by
  rw [hermiteTimeDiagonal,hermiteTimeDiagonal,hermiteTimeDiagonal,diagonal_mul_diagonal]
  congr 1
  funext k
  rw [← Real.exp_add]
  congr 1
  ring

private theorem hermiteTimeDiagonal_det (n : ℕ) (t : ℝ) :
    (hermiteTimeDiagonal n t).det = Real.exp ((∑ k : Fin n, (k.val:ℝ))*t) := by
  rw [hermiteTimeDiagonal,det_diagonal,← Real.exp_sum,Finset.sum_mul]

private theorem hermiteEvalNormalizer_pos (n : ℕ) : 0 < hermiteEvalNormalizer n := by
  unfold hermiteEvalNormalizer
  exact Finset.prod_pos fun _ _ => inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private theorem fin_prod_adjacent_div {m : ℕ} (f : Fin (m+1) → ℝ) (hf : ∀ i, f i ≠ 0) :
    (∏ i : Fin m, f i.succ / f i.castSucc) = f (Fin.last m)/f 0 := by
  have h := (Fin.prod_univ_succ f).symm.trans (Fin.prod_univ_castSucc f)
  rw [Finset.prod_div_distrib]
  have hN : (∏ i : Fin m, f i.castSucc) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hf i.castSucc
  field_simp [hf,hN]
  linarith only [h]

private theorem chamberHeatDensity_one_eq_eval {n : ℕ} (x : Fin n → ℝ) :
    chamberHeatDensity 1 (fun _ => 0) x =
      (∏ i, heatDensity 1 (x i))*(hermiteEvalMatrix x).det^2 := by
  rw [chamberHeatDensity_zero_one_eq_gaussianHermite,det_gaussianHermiteKernel,
    det_hermiteEvalMatrix,mul_pow,hermiteEvalNormalizer_sq]
  ring

/-- The stationary density and consecutive transition densities
multiply to the extended Hermite determinant on strictly ordered
configurations at a finite increasing list of times. -/
theorem multiSliceHermite_jointDensity {m n : ℕ} {t : Fin (m+1) → ℝ}
    (ht : StrictMono t) {x : Fin (m+1) → Fin n → ℝ} (hx : ∀ i, StrictMono (x i)) :
    chamberHeatDensity 1 (fun _ => 0) (x 0) *
      (∏ i : Fin m, chamberHeatDensity (1-Real.exp (t i.castSucc-t i.succ)^2)
        (fun j => Real.exp (t i.castSucc-t i.succ)*x i.castSucc j) (x i.succ)) =
      (∏ i, ∏ j, heatDensity 1 (x i j)) * (multiSliceHermiteMatrix t x).det := by
  let U := fun i => (hermiteEvalMatrix (x i))ᵀ * hermiteTimeDiagonal n (t i)
  let V := fun i => hermiteTimeDiagonal n (-t i) * hermiteEvalMatrix (x i)
  let P : Fin (m+1) → Fin (m+1) → Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i < j then Matrix.of (fun k l => mehlerKernel (Real.exp (t i-t j)) (x i k) (x j l))
    else 0
  have hP (i j : Fin (m+1)) (h : j ≤ i) : P i j = 0 := if_neg (not_lt_of_ge h)
  have hMatrix : multiSliceHermiteMatrix t x =
      Matrix.of (fun i j : Fin (m+1) × Fin n => (U i.1 * V j.1 - P i.1 j.1) i.2 j.2) := by
    have hProj (i j : Fin (m+1)) : U i * V j =
        Matrix.of (fun a b => hermiteTimeProjection n (t i-t j) (x i a) (x j b)) := by
      simp only [U,V]
      rw [← Matrix.mul_assoc,Matrix.mul_assoc ((hermiteEvalMatrix (x i))ᵀ),
        hermiteTimeDiagonal_sub]
      exact (hermiteProjectionMatrix_eq _ _ _).symm
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [multiSliceHermiteMatrix,Matrix.of_apply,Matrix.sub_apply,hProj,
      extendedHermiteKernel,P,ht.lt_iff_lt]
    split <;> simp
  have hPD (i : Fin m) : P i.castSucc i.succ =
      Matrix.of (fun k l => mehlerKernel (Real.exp (t i.castSucc-t i.succ))
        (x i.castSucc k) (x i.succ l)) := if_pos (Fin.castSucc_lt_succ (i := i))
  let G := fun i => ∏ j, heatDensity 1 (x i j)
  let D := fun i => (U i).det
  have hD (i : Fin (m+1)) : D i = (hermiteEvalMatrix (x i)).det *
      Real.exp ((∑ k : Fin n, (k.val:ℝ))*t i) := by
    rw [show D i = ((hermiteEvalMatrix (x i))ᵀ*hermiteTimeDiagonal n (t i)).det from rfl,
      Matrix.det_mul,Matrix.det_transpose,hermiteTimeDiagonal_det]
  have hE (i : Fin (m+1)) : (hermiteEvalMatrix (x i)).det ≠ 0 := by
    rw [det_hermiteEvalMatrix]
    exact mul_ne_zero (hermiteEvalNormalizer_pos n).ne'
      (det_vandermonde_ne_zero_iff.mpr (hx i).injective)
  have hD0 (i : Fin (m+1)) : D i ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (hE i) (Real.exp_ne_zero _)
  have hC (i : Fin m) :
      chamberHeatDensity (1-Real.exp (t i.castSucc-t i.succ)^2)
        (fun j => Real.exp (t i.castSucc-t i.succ)*x i.castSucc j) (x i.succ) =
      (P i.castSucc i.succ).det * G i.succ * (D i.succ / D i.castSucc) := by
    have hρ := Real.exp_pos (t i.castSucc-t i.succ)
    have hρ' : Real.exp (t i.castSucc-t i.succ) < 1 :=
      Real.exp_lt_one_iff.mpr (sub_neg.mpr (ht (Fin.castSucc_lt_succ (i := i))))
    rw [chamberHeatDensity_ou_eq_det hρ hρ' (hx _) (hx _),hPD,
      ← det_mehlerMatrix_mul_gaussian,hD,hD,det_hermiteEvalMatrix,det_hermiteEvalMatrix]
    have hExp :
        (∏ k : Fin n, Real.exp (t i.castSucc-t i.succ)^k.val) *
          Real.exp ((∑ k : Fin n, (k.val:ℝ))*t i.succ) =
          Real.exp ((∑ k : Fin n, (k.val:ℝ))*t i.castSucc) := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum,← Finset.sum_mul,← Real.exp_add]
      congr 1
      ring
    change _ = _ * (∏ j, heatDensity 1 (x i.succ j)) * _
    have hY := det_vandermonde_ne_zero_iff.mpr (hx i.castSucc).injective
    have hQ : (∏ k : Fin n, Real.exp (t i.castSucc-t i.succ)^k.val) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ hρ.ne'
    rw [← hExp]
    field_simp [hY,hQ,(hermiteEvalNormalizer_pos n).ne',Real.exp_ne_zero]
  have hV0 : (V 0).det = Real.exp ((∑ k : Fin n, (k.val:ℝ))*(-t 0)) *
      (hermiteEvalMatrix (x 0)).det := by
    simp only [V,Matrix.det_mul,hermiteTimeDiagonal_det]
  rw [chamberHeatDensity_one_eq_eval (x 0),hMatrix,
    det_timeOrdered_projection_sub_transition U V P hP]
  simp_rw [hC,Finset.prod_mul_distrib,fin_prod_adjacent_div D hD0]
  change G 0 * (hermiteEvalMatrix (x 0)).det^2 *
    (((∏ i : Fin m, (P i.castSucc i.succ).det) * ∏ i : Fin m, G i.succ) *
      (D (Fin.last m)/D 0)) =
    (∏ i, G i) * (D (Fin.last m) * (V 0).det * ∏ i : Fin m, (P i.castSucc i.succ).det)
  rw [Fin.prod_univ_succ G,hV0,hD 0,show (∑ k : Fin n, (k.val:ℝ))*(-t 0) =
    -((∑ k : Fin n, (k.val:ℝ))*t 0) by ring,Real.exp_neg]
  field_simp [hE 0,Real.exp_ne_zero]

end

end AggarwalHuang
