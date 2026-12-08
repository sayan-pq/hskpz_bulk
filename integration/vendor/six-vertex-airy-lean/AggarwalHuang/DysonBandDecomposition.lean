import AggarwalHuang.HermitianRectangularTail
import AggarwalHuang.DysonWeightedBlockBound

/-!
# Euclidean vector restriction to the occupied height bands
-/

namespace AggarwalHuang

open Matrix SixVertexJams.Dyson
open scoped InnerProductSpace

noncomputable section

variable {κ : Type*} [DecidableEq κ] {n : ℕ}

def dysonBandFiber (b : Fin n → κ) (i : κ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => b j = i)

def dysonBandDimension (b : Fin n → κ) (i : κ) : ℕ := (dysonBandFiber b i).card

def dysonBandIndices (b : Fin n → κ) (i : κ) : Fin (dysonBandDimension b i) ↪ Fin n :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe (dysonBandFiber b i))).symm.toEmbedding).trans
    (Function.Embedding.subtype _)

theorem dysonBandIndices_mem (b : Fin n → κ) (i : κ) (j : Fin (dysonBandDimension b i)) :
    b (dysonBandIndices b i j) = i :=
  (Finset.mem_filter.mp ((Fintype.equivFinOfCardEq
    (Fintype.card_coe (dysonBandFiber b i))).symm j).property).2

private theorem sum_dysonBandIndices {R : Type*} [AddCommMonoid R]
    (b : Fin n → κ) (i : κ) (f : Fin n → R) :
    (∑ j, f (dysonBandIndices b i j)) = ∑ j ∈ dysonBandFiber b i, f j := by
  let S := dysonBandFiber b i
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  calc
    _ = ∑ j : S, f j := Fintype.sum_equiv e _ _ (fun j => rfl)
    _ = _ := by rw [Finset.univ_eq_attach,Finset.sum_attach]

variable [Fintype κ]

theorem sum_sum_dysonBandIndices {R : Type*} [AddCommMonoid R]
    (b : Fin n → κ) (f : Fin n → R) :
    (∑ i, ∑ j, f (dysonBandIndices b i j)) = ∑ j, f j := by
  simp_rw [sum_dysonBandIndices]
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := b) (fun _ _ => Finset.mem_univ _) f

private def restrictDysonBand (b : Fin n → κ) (i : κ) (v : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin (dysonBandDimension b i)) :=
  WithLp.toLp 2 (fun j => v (dysonBandIndices b i j))

private theorem norm_sq_restrictDysonBand (b : Fin n → κ) (v : EuclideanSpace ℂ (Fin n)) :
    (∑ i, ‖restrictDysonBand b i v‖^2) = ‖v‖^2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  exact sum_sum_dysonBandIndices b (fun j => ‖v j‖^2)

private def scaledDysonBand (b : Fin n → κ) (i : κ) (a : Fin n → ℝ)
    (v : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin (dysonBandDimension b i)) :=
  WithLp.toLp 2 (fun j => (a (dysonBandIndices b i j):ℂ)*v (dysonBandIndices b i j))

omit [Fintype κ] in
private theorem norm_scaledDysonBand_le
    (b : Fin n → κ) (i : κ) (a : Fin n → ℝ) (v : EuclideanSpace ℂ (Fin n))
    {w : ℝ} (hw : 0 ≤ w) (ha : ∀ j, 0 ≤ a j) (hA : ∀ j, b j = i → a j ≤ w) :
    ‖scaledDysonBand b i a v‖ ≤ w*‖restrictDysonBand b i v‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change ‖(a (dysonBandIndices b i j):ℂ)*v (dysonBandIndices b i j)‖^2 ≤
    w^2*‖v (dysonBandIndices b i j)‖^2
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ha _),mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (ha _) (hA _ (dysonBandIndices_mem b i j)) _) (sq_nonneg _)

/-- Summing band-pair bilinear forms controls the quadratic form of
the diagonally weighted Hermitian matrix. -/
theorem dysonWeighted_inner_le_of_band_bounds
    (b : Fin n → κ) (a : Fin n → ℝ) (w : κ → ℝ) (x : HermitianCoordinate n → ℝ)
    (v : EuclideanSpace ℂ (Fin n)) {C t η S : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hη : 0 < η)
    (ha : ∀ j, 0 ≤ a j) (hw : ∀ i, 0 ≤ w i) (hA : ∀ j, a j ≤ w (b j))
    (hv : ‖v‖ ≤ 1) (hW : ∑ i, (w i)^2 ≤ 2/η)
    (hS : ∑ i, (w i*Real.sqrt (dysonBandDimension b i:ℝ))^2 ≤ 2*S)
    (hBlock : ∀ i j, ‖euclideanMatrixOperator
        (hermitianRectangularBlock (dysonBandIndices b i) (dysonBandIndices b j) x)‖ ≤
      C*(Real.sqrt (dysonBandDimension b i:ℝ)+Real.sqrt (dysonBandDimension b j:ℝ)+t)) :
    let av : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => (a j:ℂ)*v j)
    ‖⟪av,euclideanMatrixOperator (hermitianOfCoordinates x).val av⟫_ℂ‖ ≤
      C*(4*Real.sqrt (S/η)+2*t/η) := by
  let av : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => (a j:ℂ)*v j)
  let T (i j : κ) := euclideanMatrixOperator
    (hermitianRectangularBlock (dysonBandIndices b i) (dysonBandIndices b j) x)
  let V (i : κ) := scaledDysonBand b i a v
  let H (i j : κ) := ⟪V i,T i j (V j)⟫_ℂ
  let r (i : κ) := Real.sqrt (dysonBandDimension b i:ℝ)
  let z (i : κ) := ‖restrictDysonBand b i v‖
  have hZ : (∑ i, (z i)^2) ≤ 1 := by
    change (∑ i, ‖restrictDysonBand b i v‖^2) ≤ 1
    rw [norm_sq_restrictDysonBand]
    exact (pow_le_pow_left₀ (norm_nonneg v) hv 2).trans_eq (one_pow 2)
  have hV (i : κ) : ‖V i‖ ≤ w i*z i :=
    norm_scaledDysonBand_le b i a v (hw i) ha (fun j hj => by simpa only [hj] using hA j)
  have hH (i j : κ) : ‖H i j‖ ≤ C*(r i+r j+t)*w i*w j*z i*z j := by
    calc
      _ ≤ ‖V i‖*‖T i j (V j)‖ := norm_inner_le_norm _ _
      _ ≤ ‖V i‖*(‖T i j‖*‖V j‖) := mul_le_mul_of_nonneg_left ((T i j).le_opNorm _) (norm_nonneg _)
      _ ≤ (w i*z i)*(C*(r i+r j+t)*(w j*z j)) := by
        refine mul_le_mul (hV i) ?_ (by positivity) (mul_nonneg (hw i) (norm_nonneg _))
        exact mul_le_mul (hBlock i j) (hV j) (norm_nonneg _) (by dsimp only [r]; positivity)
      _ = _ := by ring
  have hEq : ⟪av,euclideanMatrixOperator (hermitianOfCoordinates x).val av⟫_ℂ =
      ∑ i, ∑ j, H i j := by
    let F (i j : Fin n) := star (av i)*(hermitianOfCoordinates x).val i j*av j
    change _ = ∑ i, ∑ j, _
    simp only [inner_euclideanMatrixOperator,H,T]
    change (∑ i, ∑ j, F i j) =
      ∑ i, ∑ j, ∑ l, ∑ m, F (dysonBandIndices b i l) (dysonBandIndices b j m)
    calc
      _ = ∑ i, ∑ l, ∑ j, F (dysonBandIndices b i l) j :=
        (sum_sum_dysonBandIndices b (fun i => ∑ j, F i j)).symm
      _ = ∑ i, ∑ l, ∑ j, ∑ m, F (dysonBandIndices b i l) (dysonBandIndices b j m) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        exact (sum_sum_dysonBandIndices b (F (dysonBandIndices b i l))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  change ‖⟪av,euclideanMatrixOperator (hermitianOfCoordinates x).val av⟫_ℂ‖ ≤ _
  rw [hEq]
  exact norm_block_sum_le_of_weightBudgets H w r z hC ht hη hw
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _) hZ hW hS hH

end
end AggarwalHuang
