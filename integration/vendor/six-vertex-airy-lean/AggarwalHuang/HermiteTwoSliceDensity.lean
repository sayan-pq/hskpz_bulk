import AggarwalHuang.ExtendedHermiteKernel

/-!
# Joint density of two Dyson OU slices

The product of the stationary chamber density and the chamber
transition density is the extended Hermite determinant with respect
to the Gaussian reference measures on both slices.
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory
open SixVertexJams.Dyson

noncomputable section

def hermiteEvalMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => gaussianHermite i.val (x j)

def hermiteEvalNormalizer (n : ℕ) : ℝ :=
  ∏ j : Fin n, (Real.sqrt (j.val.factorial:ℝ))⁻¹

theorem det_hermiteEvalMatrix {n : ℕ} (x : Fin n → ℝ) :
    (hermiteEvalMatrix x).det = hermiteEvalNormalizer n * (vandermonde x).det := by
  have h : hermiteEvalMatrix x =
      diagonal (fun i : Fin n => (Real.sqrt (i.val.factorial : ℝ))⁻¹) *
        Matrix.of (fun i j : Fin n => (realHermite i.val).eval (x j)) := by
    ext i j
    simp only [hermiteEvalMatrix,Matrix.of_apply,diagonal_mul,gaussianHermite,div_eq_mul_inv,mul_comm]
  rw [h,det_mul,det_realHermite_eval,det_diagonal,hermiteEvalNormalizer]

theorem hermiteEvalNormalizer_sq (n : ℕ) :
    hermiteEvalNormalizer n ^ 2 = ∏ j : Fin n, (j.val.factorial:ℝ)⁻¹ := by
  rw [hermiteEvalNormalizer,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem hermiteProjectionMatrix_eq {n : ℕ} (x y : Fin n → ℝ) (d : ℝ) :
    Matrix.of (fun i j : Fin n => hermiteTimeProjection n d (x i) (y j)) =
      (hermiteEvalMatrix x)ᵀ *
        diagonal (fun k : Fin n => Real.exp ((k.val:ℝ)*d)) *
        hermiteEvalMatrix y := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [hermiteTimeProjection,hermiteEvalMatrix,Matrix.of_apply,Matrix.mul_diagonal,
    Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

def twoSliceHermiteMatrix {n : ℕ} (s t : ℝ) (x y : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun i j => extendedHermiteKernel n
    (i.elim (fun _ => s) (fun _ => t)) (i.elim x y)
    (j.elim (fun _ => s) (fun _ => t)) (j.elim x y)

theorem det_twoSliceHermiteMatrix {n : ℕ} {s t : ℝ} (hst : s < t) (x y : Fin n → ℝ) :
    (twoSliceHermiteMatrix s t x y).det =
      (vandermonde x).det * (vandermonde y).det *
        (∏ j : Fin n, (j.val.factorial:ℝ)⁻¹) *
        (∏ j : Fin n, Real.exp (s-t)^j.val)⁻¹ *
        (Matrix.of fun i j : Fin n => mehlerKernel (Real.exp (s-t)) (x i) (y j)).det := by
  let A := hermiteEvalMatrix x
  let B := hermiteEvalMatrix y
  let D := diagonal (fun k : Fin n => Real.exp ((k.val:ℝ)*(s-t)))
  let W := diagonal (fun k : Fin n => Real.exp ((k.val:ℝ)*(t-s)))
  let P := Matrix.of fun i j : Fin n => mehlerKernel (Real.exp (s-t)) (x i) (y j)
  have hDW : D*W = 1 := by
    rw [show D*W = diagonal (fun k : Fin n => Real.exp ((k.val:ℝ)*(s-t)) *
        Real.exp ((k.val:ℝ)*(t-s))) by simp [D,W,diagonal_mul_diagonal]]
    have h : (fun k : Fin n => Real.exp ((k.val:ℝ)*(s-t)) *
        Real.exp ((k.val:ℝ)*(t-s))) = (fun _ => 1) := by
      funext k
      rw [← Real.exp_add,show (k.val:ℝ)*(s-t)+(k.val:ℝ)*(t-s)=0 by ring,Real.exp_zero]
    rw [h,diagonal_one]
  have hWD : W*D = 1 := by
    have h : W*D = D*W := by simp [W,D,diagonal_mul_diagonal,mul_comm]
    rw [h,hDW]
  letI : Invertible D := ⟨W,hWD,hDW⟩
  have hI : ⅟D = W := rfl
  have hDiag (z : Fin n → ℝ) :
      Matrix.of (fun i j : Fin n => hermiteTimeProjection n 0 (z i) (z j)) =
        (hermiteEvalMatrix z)ᵀ*hermiteEvalMatrix z := by
    rw [hermiteProjectionMatrix_eq]
    simp
  have hMatrix : twoSliceHermiteMatrix s t x y =
      fromBlocks (Aᵀ*A) (Aᵀ*D*B-P) (Bᵀ*W*A) (Bᵀ*B) := by
    rw [← hDiag x,← hDiag y,← show Matrix.of
      (fun i j : Fin n => hermiteTimeProjection n (s-t) (x i) (y j)) = Aᵀ*D*B from
        hermiteProjectionMatrix_eq x y _,← show Matrix.of
      (fun i j : Fin n => hermiteTimeProjection n (t-s) (y i) (x j)) = Bᵀ*W*A from
        hermiteProjectionMatrix_eq y x _]
    ext (i|i) (j|j) <;>
      simp [twoSliceHermiteMatrix,extendedHermiteKernel,P,hst,hst.not_gt]
  rw [hMatrix,← hI,det_twoSlice_projection_sub_transition, hI, det_hermiteEvalMatrix x,
    det_hermiteEvalMatrix y]
  rw [show W.det = (∏ j : Fin n, Real.exp (s-t)^j.val)⁻¹ by
    unfold W
    rw [det_diagonal,← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    ring]
  rw [← hermiteEvalNormalizer_sq]
  ring

theorem det_mehlerMatrix_mul_gaussian {n : ℕ} (ρ : ℝ) (x y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => mehlerKernel ρ (x i) (y j))).det *
        (∏ i, heatDensity 1 (y i)) =
      (Matrix.of (fun i j : Fin n => heatDensity (1-ρ^2) (y j-ρ*x i))).det := by
  let P := Matrix.of (fun i j : Fin n => mehlerKernel ρ (x i) (y j))
  let D := diagonal (fun i : Fin n => heatDensity 1 (y i))
  have h : P*D = Matrix.of (fun i j : Fin n => heatDensity (1-ρ^2) (y j-ρ*x i)) := by
    ext i j
    simp only [P,D,Matrix.mul_diagonal,Matrix.of_apply,mehlerKernel]
    have hf : 0 < heatDensity 1 (y j) := by unfold heatDensity; positivity
    rw [div_mul_cancel₀ _ hf.ne']
  rw [← h,det_mul,show D.det = ∏ i, heatDensity 1 (y i) from det_diagonal]

/-- The two-slice determinant is the ordered joint density, after
multiplying by the scalar Gaussian weights at each time. -/
theorem twoSliceHermite_jointDensity {n : ℕ} {s t : ℝ} (hst : s < t)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    chamberHeatDensity 1 (fun _ => 0) x *
      chamberHeatDensity (1-Real.exp (s-t)^2) (fun i => Real.exp (s-t)*x i) y =
        (∏ i, heatDensity 1 (x i))*(∏ j, heatDensity 1 (y j)) *
          (twoSliceHermiteMatrix s t x y).det := by
  let ρ := Real.exp (s-t)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ' : ρ < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hst)
  let A := ∏ i, heatDensity 1 (x i)
  let B := ∏ j, heatDensity 1 (y j)
  let C := (vandermonde x).det
  let D := (vandermonde y).det
  let G := ∏ j : Fin n, (j.val.factorial:ℝ)⁻¹
  let Q := ∏ j : Fin n, ρ^j.val
  let P := (Matrix.of fun i j : Fin n => mehlerKernel ρ (x i) (y j)).det
  have hFirst : chamberHeatDensity 1 (fun _ => 0) x = A*(C^2*G) := by
    rw [chamberHeatDensity_zero_one_eq_gaussianHermite,det_gaussianHermiteKernel]
  have hSecond : chamberHeatDensity (1-ρ^2) (fun i => ρ*x i) y = (P*B)*D/(C*Q) := by
    rw [chamberHeatDensity_ou_eq_det hρ hρ' hx hy,← det_mehlerMatrix_mul_gaussian]
  have hDet : (twoSliceHermiteMatrix s t x y).det = C*D*G*Q⁻¹*P :=
    det_twoSliceHermiteMatrix hst x y
  rw [hFirst,hSecond,hDet]
  change A*(C^2*G)*((P*B)*D/(C*Q)) = A*B*(C*D*G*Q⁻¹*P)
  have hC : C ≠ 0 := det_vandermonde_ne_zero_iff.mpr hx.injective
  have hQ : Q ≠ 0 := (Finset.prod_pos (fun (j : Fin n) _ => pow_pos hρ j.val)).ne'
  field_simp [hC,hQ]

end

end AggarwalHuang
