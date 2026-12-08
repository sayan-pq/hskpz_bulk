import AggarwalHuang.GaussianEuclideanMoments
import SixVertexJams.HermitianUnitaryCoordinates
import SixVertexJams.BrownianSupTail

/-!
# Gaussian tails for a fixed rectangular Hermitian matrix test
-/

namespace AggarwalHuang

open Matrix MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

noncomputable section

variable {p q n : ℕ}

/-- The usual complex matrix action in the Euclidean norm. -/
def euclideanMatrixOperator (A : Matrix (Fin p) (Fin q) ℂ) :
    EuclideanSpace ℂ (Fin q) →L[ℂ] EuclideanSpace ℂ (Fin p) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem inner_euclideanMatrixOperator (A : Matrix (Fin p) (Fin q) ℂ)
    (u : EuclideanSpace ℂ (Fin p)) (v : EuclideanSpace ℂ (Fin q)) :
    ⟪u,euclideanMatrixOperator A v⟫_ℂ =
      ∑ i, ∑ j, star (u i)*A i j*v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hMv (i : Fin p) : ((toEuclideanLin A) v).ofLp i = ∑ j, A i j * v.ofLp j := rfl
  simp only [euclideanMatrixOperator, LinearMap.coe_toContinuousLinearMap',
    Pi.star_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [hMv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change A i j*v j*star (u i) = star (u i)*A i j*v j
  ring

theorem norm_inner_euclideanMatrixOperator_le (A : Matrix (Fin p) (Fin q) ℂ)
    (u : EuclideanSpace ℂ (Fin p)) (v : EuclideanSpace ℂ (Fin q)) :
    ‖⟪u,euclideanMatrixOperator A v⟫_ℂ‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖A i j‖^2)*‖u‖*‖v‖ := by
  rw [inner_euclideanMatrixOperator,← Fintype.sum_prod_type
    (fun ij : Fin p × Fin q => star (u ij.1)*A ij.1 ij.2*v ij.2)]
  let a (ij : Fin p × Fin q) := ‖A ij.1 ij.2‖
  let w (ij : Fin p × Fin q) := ‖u ij.1‖*‖v ij.2‖
  have hSq : (∑ ij, w ij ^ 2) = ‖u‖^2*‖v‖^2 := by
    simp only [w,mul_pow,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,
      EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ ij, a ij*w ij := by
      refine (norm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro ij _
      simp only [a,w,norm_mul,norm_star]
      ring
    _ ≤ Real.sqrt (∑ ij, a ij ^ 2)*Real.sqrt (∑ ij, w ij ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      rw [hSq,← mul_pow,Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Fintype.sum_prod_type,mul_assoc]

private theorem hermitianFrobenius_eq_coordinateSq (x : HermitianCoordinate n → ℝ) :
    (∑ i, ∑ j, ‖(hermitianOfCoordinates x).val i j‖^2) = ∑ k, x k^2 := by
  let A := hermitianOfCoordinates x
  rw [← trace_sq_hermitianOfCoordinates]
  change (∑ i, ∑ j, ‖A.val i j‖^2) = (A.val^2).trace.re
  simp only [pow_two A.val,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← A.property.apply j i]
  change _ = (A.val i j * conj (A.val i j)).re
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The submatrix with row and column embeddings in a Hermitian normal matrix. -/
def hermitianRectangularBlock (e : Fin p ↪ Fin n) (f : Fin q ↪ Fin n)
    (x : HermitianCoordinate n → ℝ) : Matrix (Fin p) (Fin q) ℂ :=
  fun i j => (hermitianOfCoordinates x).val (e i) (f j)

private theorem hermitianRectangularBlock_frobenius_le
    (e : Fin p ↪ Fin n) (f : Fin q ↪ Fin n) (x : EuclideanSpace ℝ (HermitianCoordinate n)) :
    (∑ i, ∑ j, ‖hermitianRectangularBlock e f x i j‖^2) ≤ ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,show (∑ i, ‖x i‖^2) = ∑ i, x i^2 from by
    simp only [Real.norm_eq_abs,sq_abs],← hermitianFrobenius_eq_coordinateSq]
  rw [← Fintype.sum_prod_type (fun ij : Fin p × Fin q =>
    ‖hermitianRectangularBlock e f x ij.1 ij.2‖^2),
    ← Fintype.sum_prod_type (fun ij : Fin n × Fin n => ‖(hermitianOfCoordinates x).val ij.1 ij.2‖^2)]
  let ef := e.prodMap f
  let H (ij : Fin n × Fin n) := ‖(hermitianOfCoordinates x).val ij.1 ij.2‖^2
  change (∑ ij, H (ef ij)) ≤ ∑ ij, H ij
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

private def hermitianRectangularLinearTest (e : Fin p ↪ Fin n) (f : Fin q ↪ Fin n)
    (u : EuclideanSpace ℂ (Fin p)) (v : EuclideanSpace ℂ (Fin q)) :
    (HermitianCoordinate n → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ⟪u,euclideanMatrixOperator (hermitianRectangularBlock e f x) v⟫_ℂ
  map_add' := by
    intro x y
    simp only [inner_euclideanMatrixOperator,hermitianRectangularBlock,
      hermitianOfCoordinates_add,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [inner_euclideanMatrixOperator,hermitianRectangularBlock,
      hermitianOfCoordinates_smul,Matrix.smul_apply,Complex.real_smul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The bilinear form as a complex-valued real linear functional of
the independent normal coordinates. -/
def hermitianRectangularTest (e : Fin p ↪ Fin n) (f : Fin q ↪ Fin n)
    (u : EuclideanSpace ℂ (Fin p)) (v : EuclideanSpace ℂ (Fin q)) :
    EuclideanSpace ℝ (HermitianCoordinate n) →L[ℝ] ℂ :=
  ((hermitianRectangularLinearTest e f u v).comp
    (WithLp.linearEquiv 2 ℝ (HermitianCoordinate n → ℝ)).toLinearMap).toContinuousLinearMap

theorem hermitianRectangularTest_apply (e : Fin p ↪ Fin n) (f : Fin q ↪ Fin n)
    (u : EuclideanSpace ℂ (Fin p)) (v : EuclideanSpace ℂ (Fin q))
    (x : EuclideanSpace ℝ (HermitianCoordinate n)) :
    hermitianRectangularTest e f u v x =
      ⟪u,euclideanMatrixOperator (hermitianRectangularBlock e f x) v⟫_ℂ := rfl

theorem hermitianRectangularTest_apply_bound (e : Fin p ↪ Fin n) (f : Fin q ↪ Fin n)
    (u : EuclideanSpace ℂ (Fin p)) (v : EuclideanSpace ℂ (Fin q))
    (x : EuclideanSpace ℝ (HermitianCoordinate n)) :
    ‖hermitianRectangularTest e f u v x‖ ≤ ‖x‖*‖u‖*‖v‖ := by
  rw [hermitianRectangularTest_apply]
  apply (norm_inner_euclideanMatrixOperator_le _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (Real.sqrt_le_sqrt (hermitianRectangularBlock_frobenius_le e f x)).trans_eq
    (Real.sqrt_sq (norm_nonneg _))

private theorem standardGaussianEuclidean_realLinear_tail
    {ι : Type*} [Fintype ι] (F : EuclideanSpace ℝ ι →L[ℝ] ℝ) (hF : ‖F‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    standardGaussianEuclidean ι {x | r < |F x|} ≤ ENNReal.ofReal (2*Real.exp (-r^2/2)) := by
  let E : Set ℝ := {y | r < |y|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable : Measurable (fun x : ℝ => |x|))
  have hScale := gaussianReal_map_const_mul (μ := (0:ℝ)) (v := (1:ℝ≥0)) ‖F‖
  rw [mul_zero,mul_one] at hScale
  change (gaussianReal 0 1).map (fun y : ℝ => ‖F‖*y) = gaussianReal 0 (‖F‖₊^2) at hScale
  have hM : Measurable (fun y : ℝ => ‖F‖*y) := by fun_prop
  change standardGaussianEuclidean ι (F ⁻¹' E) ≤ _
  rw [← Measure.map_apply F.continuous.measurable hE,map_standardGaussianEuclidean_linearTest,
    ← hScale,Measure.map_apply hM hE]
  refine (measure_mono (show (fun y : ℝ => ‖F‖*y) ⁻¹' E ⊆ E from fun y hy => ?_)).trans ?_
  · change r < |‖F‖*y| at hy
    rw [abs_mul,abs_of_nonneg (norm_nonneg F)] at hy
    exact hy.trans_le ((mul_le_mul_of_nonneg_right hF (abs_nonneg y)).trans_eq (one_mul _))
  · exact (gaussianReal_standard_abs_tail r r hr).trans_eq (by congr 2; ring)

/-- Uniform Gaussian tails for the complex bilinear form at any two
unit directions in the selected rows and columns. -/
theorem hermitianRectangularTest_tail (e : Fin p ↪ Fin n) (f : Fin q ↪ Fin n)
    (u : EuclideanSpace ℂ (Fin p)) (v : EuclideanSpace ℂ (Fin q))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    standardGaussianEuclidean (HermitianCoordinate n)
      {x | r < ‖hermitianRectangularTest e f u v x‖} ≤
      ENNReal.ofReal (4*Real.exp (-r^2/8)) := by
  let F := hermitianRectangularTest e f u v
  let FR := Complex.reCLM.comp F
  let FI := Complex.imCLM.comp F
  have hF (x) : ‖F x‖ ≤ ‖x‖ := by
    simpa only [hu,hv,mul_one] using hermitianRectangularTest_apply_bound e f u v x
  have hFR : ‖FR‖ ≤ 1 := by
    refine FR.opNorm_le_bound zero_le_one fun x => ?_
    exact (Complex.abs_re_le_norm _).trans ((hF x).trans_eq (one_mul _).symm)
  have hFI : ‖FI‖ ≤ 1 := by
    refine FI.opNorm_le_bound zero_le_one fun x => ?_
    exact (Complex.abs_im_le_norm _).trans ((hF x).trans_eq (one_mul _).symm)
  let E : Set (EuclideanSpace ℝ (HermitianCoordinate n)) := {x | r < ‖F x‖}
  let ER : Set (EuclideanSpace ℝ (HermitianCoordinate n)) := {x | r/2 < |FR x|}
  let EI : Set (EuclideanSpace ℝ (HermitianCoordinate n)) := {x | r/2 < |FI x|}
  have hSub : E ⊆ ER ∪ EI := by
    intro x hx
    by_contra h
    have hR : |(F x).re| ≤ r/2 := le_of_not_gt (fun hR => h (Or.inl hR))
    have hI : |(F x).im| ≤ r/2 := le_of_not_gt (fun hI => h (Or.inr hI))
    have hN := Complex.norm_le_abs_re_add_abs_im (F x)
    change r < ‖F x‖ at hx
    linarith only [hR,hI,hN,hx]
  change standardGaussianEuclidean _ E ≤ _
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (standardGaussianEuclidean_realLinear_tail FR hFR (by positivity : 0 ≤ r/2))
    (standardGaussianEuclidean_realLinear_tail FI hFI (by positivity : 0 ≤ r/2))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring_nf

end

end AggarwalHuang
