module

public import HalfSpaceKPZ.Polymer.CompactPropagationQuadrature
public import HalfSpaceKPZ.Polymer.EynardMehtaAtomic

import Mathlib.Algebra.Ring.GeomSum

/-! # Endpoint propagations and the compact extended kernel -/

noncomputable section

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The sum of the nonempty propagations over a finite time horizon. -/
@[expose] def propagationSum {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → X → ℝ) (k : ℕ) (x y : X) : ℝ :=
  ∑ m ∈ Finset.range k, kernelPropagation μ B m x y

/-- The initial modes after propagating forward to a point. -/
@[expose] def propagatedInitial {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → X → ℝ) (k : ℕ) (F : ι → X → ℝ) (i : ι) (x : X) : ℝ :=
  F i x + ∫ z, F i z * propagationSum μ B k z x ∂μ

/-- The terminal modes after propagating backwards to a point. -/
@[expose] def propagatedTerminal {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → X → ℝ) (k : ℕ) (G : ι → X → ℝ) (i : ι) (x : X) : ℝ :=
  G i x + ∫ z, propagationSum μ B k x z * G i z ∂μ

/-- The matrix of the initial modes paired with the propagated terminal modes. -/
@[expose] def propagationPairing {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → X → ℝ) (k : ℕ) (F G : ι → X → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x, F i x * propagatedTerminal μ B k G j x ∂μ

/-- The extended kernel assembled from the two endpoint propagations and
the inverse pairing matrix. -/
@[expose] def compactExtendedKernel {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [DecidableEq ι] (μ : Measure X) (B : X → X → ℝ)
    (k : ℕ) (F G : ι → X → ℝ) (x y : X) : ℝ :=
  (∑ i, propagatedTerminal μ B k G i x *
    ∑ j, (propagationPairing μ B k F G)⁻¹ i j * propagatedInitial μ B k F j y) -
    propagationSum μ B k x y

variable {J ι : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype J] [Fintype ι] [DecidableEq ι]

/-- The finite reference measure of nonnegative quadrature weights. -/
@[expose] def atomicWeights (w : J → ℝ) : Measure J :=
  ∑ j : J, ENNReal.ofReal (w j) • Measure.dirac j

section

variable [DecidableEq J]

private theorem propagationSum_mul_diagonal (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (B : J → J → ℝ) (k : ℕ) :
    Matrix.of (propagationSum (atomicWeights w) B k) * diagonal w =
      ∑ m ∈ Finset.range k, (Matrix.of B * diagonal w)^(m+1) := by
  have hMat : Matrix.of (propagationSum (atomicWeights w) B k) =
      ∑ m ∈ Finset.range k, Matrix.of (kernelPropagation (atomicWeights w) B m) := by
    ext i j
    simp only [Matrix.of_apply, propagationSum, Matrix.sum_apply]
  rw [hMat, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ kernelPropagation_finite_atomic w hw B m

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
private theorem geomSum_eq_one_add_positive (B : Matrix J J ℝ) (k : ℕ) :
    (∑ m ∈ Finset.range (k+1), B^m) = 1 + ∑ m ∈ Finset.range k, B^(m+1) := by
  rw [Finset.sum_range_succ', pow_zero, add_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem atomic_endpoint_matrices (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (B : J → J → ℝ) (k : ℕ) (F G : ι → J → ℝ) :
    let W := diagonal w
    let H := ∑ m ∈ Finset.range (k+1), (Matrix.of B * W)^m
    let Fw : Matrix ι J ℝ := Matrix.of F * W
    let G₀ : Matrix J ι ℝ := Matrix.of (fun j i ↦ G i j)
    H * G₀ = Matrix.of (fun j i ↦ propagatedTerminal (atomicWeights w) B k G i j) ∧
    Fw * H = Matrix.of (propagatedInitial (atomicWeights w) B k F) * W := by
  intro W H Fw G₀
  have hH : H = 1 + Matrix.of (propagationSum (atomicWeights w) B k) * W := by
    dsimp only [H,W]
    rw [geomSum_eq_one_add_positive, propagationSum_mul_diagonal w hw]
  constructor
  · rw [hH, Matrix.add_mul, Matrix.one_mul]
    ext j i
    simp only [Matrix.add_apply, G₀, propagatedTerminal, atomicWeights, integral_finite_atomic w hw]
    rw [Matrix.mul_apply]
    simp only [W, Matrix.mul_diagonal, Matrix.of_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  · rw [hH, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    change Matrix.of F * W + (Fw * Matrix.of (propagationSum (atomicWeights w) B k)) * W = _
    rw [← Matrix.add_mul]
    congr 1
    ext i j
    simp only [Matrix.add_apply]
    rw [Matrix.mul_apply]
    simp only [Fw,W,Matrix.mul_diagonal, Matrix.of_apply, propagatedInitial, atomicWeights,
      integral_finite_atomic w hw]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- The scalar endpoint pairing is exactly the spatial matrix pairing on
weighted atoms. -/
theorem propagationPairing_finite_atomic [Fintype ι] [DecidableEq ι] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (B : J → J → ℝ) (k : ℕ) (F G : ι → J → ℝ) :
    propagationPairing (atomicWeights w) B k F G =
      (Matrix.of F * diagonal w) *
        (∑ m ∈ Finset.range (k+1), (Matrix.of B * diagonal w)^m) *
          (Matrix.of (fun j i ↦ G i j)) := by
  rw [Matrix.mul_assoc, (atomic_endpoint_matrices w hw B k F G).1]
  ext i j
  rw [Matrix.mul_apply]
  simp only [propagationPairing, Matrix.mul_diagonal, Matrix.of_apply, atomicWeights,
    integral_finite_atomic w hw]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem compactExtendedKernel_weighted_matrix (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (B : J → J → ℝ) (k : ℕ) (F G : ι → J → ℝ) :
    let W := diagonal w
    let H := ∑ m ∈ Finset.range (k+1), (Matrix.of B * W)^m
    let Fw : Matrix ι J ℝ := Matrix.of F * W
    let G₀ : Matrix J ι ℝ := Matrix.of (fun j i ↦ G i j)
    let M := (propagationPairing (atomicWeights w) B k F G)⁻¹
    Matrix.of (compactExtendedKernel (atomicWeights w) B k F G) * W =
      H*G₀*M*Fw*H-(H-1) := by
  intro W H Fw G₀ M
  have hH : H-1 = Matrix.of (propagationSum (atomicWeights w) B k) * W := by
    dsimp only [H,W]
    rw [geomSum_eq_one_add_positive, propagationSum_mul_diagonal w hw]
    abel
  rw [hH, show H*G₀*M*Fw*H = (H*G₀)*(M*(Fw*H)) by simp only [Matrix.mul_assoc]]
  obtain ⟨hG,hF⟩ := atomic_endpoint_matrices w hw B k F G
  rw [show H*G₀ = _ from hG, show Fw*H = _ from hF]
  let U : Matrix J ι ℝ := Matrix.of (fun j i ↦ propagatedTerminal (atomicWeights w) B k G i j)
  let V : Matrix ι J ℝ := Matrix.of (propagatedInitial (atomicWeights w) B k F)
  let P : Matrix J J ℝ := Matrix.of (propagationSum (atomicWeights w) B k)
  have hExt : Matrix.of (compactExtendedKernel (atomicWeights w) B k F G) = U*(M*V)-P := by
    ext i j
    simp only [U, V, M, P, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, compactExtendedKernel]
  change _ = U*(M*(V*W))-P*W
  rw [hExt, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]

end

/-- The compact extended kernel on finite atoms has the masked-to-uncut
pairing determinant ratio. -/
theorem gramFredholmDet_compactExtendedKernel_finite_atomic [LinearOrder J]
    (w d : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hd₀ : ∀ j, 0 ≤ d j) (hd₁ : ∀ j, d j ≤ 1)
    (B : J → J → ℝ) (k : ℕ) (F G : ι → J → ℝ)
    (hB : (Matrix.of B * diagonal w).IsUpperTriangular) (hdiag : ∀ i, B i i = 0)
    (hPow : (Matrix.of B * diagonal w)^(k+1) = 0)
    (hPowD : ((Matrix.of B * diagonal w)*(1-diagonal d))^(k+1) = 0)
    (hNZ : (propagationPairing (atomicWeights w) B k F G).det ≠ 0) :
    gramFredholmDet (atomicWeights (fun j ↦ w j*d j))
      (compactExtendedKernel (atomicWeights w) B k F G) =
      (propagationPairing (atomicWeights (fun j ↦ w j*(1-d j))) B k F G).det /
        (propagationPairing (atomicWeights w) B k F G).det := by
  let W := diagonal w
  let D := diagonal d
  let T := Matrix.of B * W
  let H := ∑ m ∈ Finset.range (k+1), T^m
  let Q := ∑ m ∈ Finset.range (k+1), (T*(1-D))^m
  let Fw : Matrix ι J ℝ := Matrix.of F * W
  let G₀ : Matrix J ι ℝ := Matrix.of (fun j i ↦ G i j)
  let A := propagationPairing (atomicWeights w) B k F G
  let M := A⁻¹
  have hH : H*(1-T) = 1 := by dsimp only [H,T]; rw [geom_sum_mul_neg,hPow,sub_zero]
  have hQ : (1-T*(1-D))*Q = 1 := by dsimp only [Q,T,D]; rw [mul_neg_geom_sum,hPowD,sub_zero]
  have hA : A = Fw*H*G₀ := propagationPairing_finite_atomic w hw B k F G
  have hM : M*(Fw*H*G₀) = 1 := by
    rw [← hA]
    exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hNZ)
  have hDiag : ∀ i, T i i = 0 := by intro i; simp [T,W,hdiag]
  have hK := compactExtendedKernel_weighted_matrix w hw B k F G
  have hEM := gramFredholmDet_finite_eynardMehta w d hw hd₀
    (compactExtendedKernel (atomicWeights w) B k F G) T H Q Fw G₀ M
    hB hDiag hH hQ hM hK
  change gramFredholmDet _ _ = _
  rw [show gramFredholmDet (atomicWeights (fun j ↦ w j*d j))
    (compactExtendedKernel (atomicWeights w) B k F G) = _ from hEM]
  have hCut : W*(1-D) = diagonal (fun j ↦ w j*(1-d j)) := by
    have hD : (1-D) = diagonal (fun j ↦ 1-d j) := by
      dsimp only [D]
      rw [← diagonal_one, ← diagonal_sub]
    rw [hD, diagonal_mul_diagonal]
  rw [propagationPairing_finite_atomic _ (fun j ↦ mul_nonneg (hw j) (sub_nonneg.mpr (hd₁ j)))]
  change M.det * (Fw*(1-D)*Q*G₀).det = _ / A.det
  have hFcut : Fw*(1-D) = Matrix.of F * diagonal (fun j ↦ w j*(1-d j)) := by
    unfold Fw
    rw [Matrix.mul_assoc,hCut]
  have hQcut : Q = ∑ m ∈ Finset.range (k+1),
      (Matrix.of B * diagonal (fun j ↦ w j*(1-d j)))^m := by
    have hTc : T*(1-D) = Matrix.of B * diagonal (fun j ↦ w j*(1-d j)) := by
      unfold T
      rw [Matrix.mul_assoc,hCut]
    simp only [Q,hTc]
  rw [hFcut,hQcut,show M.det = A.det⁻¹ by
    exact (Matrix.det_nonsing_inv A).trans (Ring.inverse_eq_inv _),div_eq_mul_inv]
  exact mul_comm _ _

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
private theorem matrix_pow_eq_zero_of_step_labels [DecidableEq J] (k : ℕ)
    (ℓ : J → ℕ) (hℓ : ∀ x, ℓ x ≤ k) (B : Matrix J J ℝ)
    (hB : ∀ x y, ℓ y ≠ ℓ x+1 → B x y = 0) : B^(k+1) = 0 := by
  have hP (m : ℕ) (x y : J) (h : ℓ y ≠ ℓ x+m) : (B^m) x y = 0 := by
    induction m generalizing x y with
    | zero =>
      rw [pow_zero, Matrix.one_apply_ne]
      intro he
      subst y
      exact h (by simp)
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : ℓ z = ℓ x+m
      · rw [hB z y (by omega), mul_zero]
      · rw [ih x z hz, zero_mul]
  ext x y
  exact hP _ x y (by have := hℓ y; omega)

/-- Adjacent-level propagation and bounded time labels supply the
triangularity and the finite resolvents for both masks. -/
theorem gramFredholmDet_compactExtendedKernel_finite_labelled [LinearOrder J]
    (w d : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hd₀ : ∀ j, 0 ≤ d j) (hd₁ : ∀ j, d j ≤ 1)
    (B : J → J → ℝ) (k : ℕ) (ℓ : J → ℕ) (hℓ : ∀ j, ℓ j ≤ k)
    (hOrder : ∀ x y, ℓ x < ℓ y → x < y)
    (hB : ∀ x y, ℓ y ≠ ℓ x+1 → B x y = 0)
    (F G : ι → J → ℝ) (hNZ : (propagationPairing (atomicWeights w) B k F G).det ≠ 0) :
    gramFredholmDet (atomicWeights (fun j ↦ w j*d j))
      (compactExtendedKernel (atomicWeights w) B k F G) =
      (propagationPairing (atomicWeights (fun j ↦ w j*(1-d j))) B k F G).det /
        (propagationPairing (atomicWeights w) B k F G).det := by
  let P := Matrix.of B * diagonal w
  have hP (x y : J) (hn : ℓ y ≠ ℓ x+1) : P x y = 0 := by
    simp [P,Matrix.mul_diagonal,hB x y hn]
  have hTri : P.IsUpperTriangular := by
    intro x y hy
    change y < x at hy
    apply hP
    intro he
    exact hy.not_gt (hOrder x y (by omega))
  have hDiag (x : J) : B x x = 0 := hB x x (by omega)
  have hPow := matrix_pow_eq_zero_of_step_labels k ℓ hℓ P hP
  have hD : (1-diagonal d : Matrix J J ℝ) = diagonal (fun j ↦ 1-d j) := by
    rw [← diagonal_one, ← diagonal_sub]
  have hPowD : (P*(1-diagonal d))^(k+1) = 0 := by
    rw [hD]
    apply matrix_pow_eq_zero_of_step_labels k ℓ hℓ
    intro x y hy
    rw [Matrix.mul_diagonal,hP x y hy,zero_mul]
  exact gramFredholmDet_compactExtendedKernel_finite_atomic w d hw hd₀ hd₁ B k F G
    hTri hDiag hPow hPowD hNZ

end HalfSpaceKPZ.Polymer
