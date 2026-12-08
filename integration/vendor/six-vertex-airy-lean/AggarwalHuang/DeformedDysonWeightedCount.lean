import AggarwalHuang.DeformedDysonProjection
import AggarwalHuang.GUECountConcentration

/-!
# Weighted multiplicative moments of finite deformed Dyson motion
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory
open SixVertexJams.Dyson

noncomputable section

/-- The number of particle labels whose positions belong to `S`. -/
def dysonCountIn {ι : Type*} [Fintype ι] (S : Set ℝ) (y : ι → ℝ) : ℕ := by
  classical
  exact ∑ i, if y i ∈ S then 1 else 0

@[simp] theorem dysonCountIn_Ioi {ι : Type*} [Fintype ι] (s : ℝ) (y : ι → ℝ) :
    dysonCountIn (Ioi s) y = gueCountAbove s y := by
  classical
  simp only [dysonCountIn,gueCountAbove,mem_Ioi]

theorem dysonCountIn_le_card {ι : Type*} [Fintype ι] (S : Set ℝ) (y : ι → ℝ) :
    dysonCountIn S y ≤ Fintype.card ι := by
  classical
  unfold dysonCountIn
  exact (Finset.sum_le_sum (g := fun _ => 1) fun i _ => by split <;> simp).trans_eq (by simp)

theorem measurable_dysonCountIn {ι : Type*} [Fintype ι] {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (dysonCountIn (ι := ι) S) := by
  classical
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite ((measurable_pi_apply i) hS) measurable_const measurable_const

/-- Compression by a measurable region in the biorthogonal heat and dual basis. -/
def dysonRegionCompression {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (S : Set ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ y in S, heatDensity t (y-x i)*dysonDualPolynomial t x j y

theorem integrable_dyson_weight_pair {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ)
    {w : ℝ → ℝ} (hw : Measurable w) {B : ℝ} (hW : ∀ y, ‖w y‖ ≤ B) (i j : Fin n) :
    Integrable (fun y => heatDensity t (y-x i)*(dysonDualPolynomial t x j y*w y)) volume := by
  let f (y : ℝ) := heatDensity t (y-x i)*dysonDualPolynomial t x j y
  have hf : Integrable f volume := integrable_heatDensity_mul_dysonDual ht x i j
  have hB : 0 ≤ B := (norm_nonneg (w 0)).trans (hW 0)
  have hMeas : AEStronglyMeasurable (fun y => f y*w y) volume :=
    hf.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hI := (hf.mul_const B).mono hMeas (ae_of_all _ fun y => by
    simp only [norm_mul,Real.norm_of_nonneg hB,f]
    exact mul_le_mul_of_nonneg_left (hW y) (by positivity))
  simpa only [f,mul_assoc] using hI

private def dysonWeightedDet {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ) (y : Fin n → ℝ) : ℝ :=
  (Matrix.of (fun i j : Fin n => heatDensity t (y j-x i))).det *
    (Matrix.of (fun i j : Fin n => dysonDualPolynomial t x i (y j)*w (y j))).det

private theorem dysonWeightedDet_perm {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    dysonWeightedDet t x w (y ∘ σ) = dysonWeightedDet t x w y := by
  unfold dysonWeightedDet
  let A := Matrix.of (fun i j : Fin n => heatDensity t (y j-x i))
  let B := Matrix.of (fun i j : Fin n => dysonDualPolynomial t x i (y j)*w (y j))
  change (A.submatrix id σ).det*(B.submatrix id σ).det = A.det*B.det
  rw [Matrix.det_permute',Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem dysonWeightedDet_zero_of_collision {n : ℕ} {t : ℝ} {x : Fin n → ℝ} {w : ℝ → ℝ}
    {y : Fin n → ℝ} (hy : ¬ Function.Injective y) : dysonWeightedDet t x w y = 0 := by
  simp only [Function.Injective] at hy
  push_neg at hy
  obtain ⟨i,j,hij,hne⟩ := hy
  unfold dysonWeightedDet
  rw [Matrix.det_zero_of_column_eq hne (fun _ => by simp only [Matrix.of_apply,hij]),zero_mul]

private theorem dysonWeightedDet_eq_kernel {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (y : Fin n → ℝ) :
    dysonWeightedDet t x w y =
      (Matrix.of (fun i j : Fin n => dysonDeformedKernel t x (y i) (y j))).det * ∏ j, w (y j) := by
  let H := Matrix.of (fun i j : Fin n => heatDensity t (y j-x i))
  let D := Matrix.of (fun i j : Fin n => dysonDualPolynomial t x i (y j))
  let W := Matrix.diagonal (fun j : Fin n => w (y j))
  have hW : Matrix.of (fun i j : Fin n => dysonDualPolynomial t x i (y j)*w (y j)) =
      D*W := by ext i j; simp [D,W,Matrix.mul_diagonal]
  have hK : Matrix.of (fun i j : Fin n => dysonDeformedKernel t x (y i) (y j)) = Dᵀ*H := by
    ext i j
    simp [Matrix.mul_apply,D,H,dysonDeformedKernel_eq_dual_sum]
  rw [dysonWeightedDet,hW,hK,show Matrix.of (fun i j : Fin n => heatDensity t (y j-x i)) = H from rfl,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    show W.det = ∏ j : Fin n, w (y j) from Matrix.det_diagonal]
  ring

/-- The finite Dyson determinant formula for any bounded measurable weight,
including signed weights and products of weights on several regions. -/
theorem integral_prod_dysonMotionMeasure_deformed {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {w : ℝ → ℝ} (hw : Measurable w) {B : ℝ} (hW : ∀ y, ‖w y‖ ≤ B) :
    (∫ y, (∏ j, w (y j)) ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      (Matrix.of fun i j : Fin n =>
        ∫ y, heatDensity t (y-x.val i)*(dysonDualPolynomial t x.val j y*w y)).det := by
  let P := dysonWeightedDet t x.val w
  let A (i : Fin n) (y : ℝ) := heatDensity t (y-x.val i)
  let B (j : Fin n) (y : ℝ) := dysonDualPolynomial t x.val j y*w y
  have hAB (i j : Fin n) : Integrable (fun y => A i y*B j y) volume :=
    integrable_dyson_weight_pair ht x.val hw hW i j
  have hP : Integrable P (Measure.pi fun _ : Fin n => volume) :=
    integrable_evalDet_mul_evalDet A B volume hAB
  have hPV : Integrable P volume := by simpa only [volume_pi] using hP
  have hI : (∫ y, P y) = (n.factorial:ℝ)*(Matrix.of (fun i j : Fin n => ∫ y, A i y*B j y)).det := by
    rw [volume_pi]
    change (∫ y, (Matrix.of (fun i j : Fin n => A i (y j))).det*
      (Matrix.of (fun i j : Fin n => B i (y j))).det ∂Measure.pi fun _ : Fin n => volume) = _
    rw [integral_evalDet_mul_evalDet A B volume hAB,Fintype.card_fin]
  have hM : (∫ y, (∏ j, w (y j)) ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      ∫ y in strictChamber n, P y := by
    rw [integral_dysonMotionMeasure ht]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet] with y hy
    rw [dysonMotion_strictDensity_eq_deformed_det ht x.property hy]
    exact (dysonWeightedDet_eq_kernel t x.val w y).symm
  rw [hM]
  have hC := (integral_eq_factorial_mul_integral_strictChamber P hPV
    (dysonWeightedDet_perm t x.val w) (fun _ => dysonWeightedDet_zero_of_collision)).symm.trans hI
  exact (mul_left_cancel₀ (show (n.factorial:ℝ) ≠ 0 by exact_mod_cast (Nat.factorial_ne_zero n))) hC

/-- The generating determinant of the number of particles in any measurable set. -/
theorem integral_pow_dysonCountIn_deformed {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {S : Set ℝ} (hS : MeasurableSet S) (v : ℝ) :
    (∫ y, (1+v)^(dysonCountIn S y) ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) =
      (1+v • dysonRegionCompression t x.val S).det := by
  classical
  let w (y : ℝ) := if y ∈ S then 1+v else 1
  have hw : Measurable w := Measurable.ite hS measurable_const measurable_const
  have hB (y : ℝ) : ‖w y‖ ≤ max 1 ‖1+v‖ := by
    by_cases h : y ∈ S
    · simpa only [w,if_pos h] using le_max_right (1:ℝ) ‖1+v‖
    · simpa only [w,if_neg h,norm_one] using le_max_left (1:ℝ) ‖1+v‖
  have hP (y : Fin n → ℝ) : (1+v)^(dysonCountIn S y) = ∏ j, w (y j) := by
    rw [dysonCountIn,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : y j ∈ S <;> simp [w,hj]
  simp_rw [hP]
  rw [integral_prod_dysonMotionMeasure_deformed ht x hw hB]
  congr 1
  ext i j
  let f (y : ℝ) := heatDensity t (y-x.val i)*dysonDualPolynomial t x.val j y
  have hf : Integrable f volume := integrable_heatDensity_mul_dysonDual ht x.val i j
  have hWeight (y : ℝ) : heatDensity t (y-x.val i)*(dysonDualPolynomial t x.val j y*w y) =
      f y+v*S.indicator f y := by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      simp only [w,if_pos hy,f]
      ring
    · simp [w,hy,f]
  simp_rw [Matrix.of_apply,hWeight]
  rw [integral_add hf ((hf.indicator hS).const_mul _),integral_const_mul,integral_indicator hS]
  simp only [f,dysonDeformed_biorthogonal ht x.property,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    dysonRegionCompression,Matrix.of_apply]

end
end AggarwalHuang
