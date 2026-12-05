module

public import HalfSpaceKPZ.Probability.BrownianBridgeDensity
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # The Vandermonde normalizer for one lower interlacing row -/

noncomputable section
public section

open Matrix MeasureTheory Set
open scoped Matrix

namespace HalfSpaceKPZ.Polymer

private theorem det_firstDifferenceMatrix_one (n : ℕ) : (firstDifferenceMatrix n).det = 1 := by
  have h : (firstDifferenceMatrix n).IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := (show i < j from hij).ne
    have hij' : i.val < j.val := hij
    have hnot : j.val+1 ≠ i.val := by omega
    simp [firstDifferenceMatrix,hne,hnot]
  rw [det_of_isLowerTriangular _ h]
  simp [firstDifferenceMatrix]

/-- A determinant with constant first column is unchanged by taking consecutive
row differences and deleting the first row and column. -/
theorem det_successorDifferences_of_firstColumn_one {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hA : ∀ i, A i 0 = 1) :
    (Matrix.of (fun i j : Fin n ↦ A i.succ j.succ-A i.castSucc j.succ)).det = A.det := by
  let D := firstDifferenceMatrix (n+1) * A
  have hDet : D.det = A.det := by
    rw [show D = firstDifferenceMatrix (n+1)*A from rfl,det_mul,det_firstDifferenceMatrix_one,one_mul]
  have hRow (i : Fin n) (j : Fin (n+1)) :
      D i.succ j = A i.succ j-A i.castSucc j := by
    change (firstDifferenceMatrix (n+1)).mulVec (fun k ↦ A k j) i.succ = _
    rw [firstDifferenceMatrix_mulVec_eval]
    have he : ¬i.succ.val = 0 := by simp
    rw [dite_eq_right he]
    congr 1
  have hTop : D 0 0 = 1 := by
    change (firstDifferenceMatrix (n+1)).mulVec (fun k ↦ A k 0) 0 = 1
    rw [firstDifferenceMatrix_mulVec_eval]
    simp [hA]
  have hBlock : D.submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of (fun i j : Fin n ↦ A i.succ j.succ-A i.castSucc j.succ) := by
    ext i j
    simp only [submatrix_apply,Fin.succAbove_zero,of_apply]
    exact hRow i j.succ
  rw [← hDet,det_succ_column_zero,Fin.sum_univ_succ]
  have hZero : (∑ i : Fin n, (-1:ℝ)^i.succ.val * D i.succ 0 * (D.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hRow]
    simp [hA]
  rw [hZero,hTop,hBlock]
  simp

/-- A Vandermonde determinant is unchanged by taking consecutive row
differences, then deleting the first row and the constant column. -/
theorem det_vandermonde_successorDifferences {n : ℕ} (x : Fin (n+1) → ℝ) :
    (Matrix.of (fun i j : Fin n ↦ x i.succ^(j.val+1)-x i.castSucc^(j.val+1))).det =
      (Matrix.vandermonde x).det :=
  det_successorDifferences_of_firstColumn_one (Matrix.vandermonde x) (by simp [Matrix.vandermonde])

private theorem integral_vandermonde_eq_integratedColumns {n : ℕ} (a b : Fin n → ℝ) :
    (∫ y in Set.univ.pi (fun i ↦ Ioo (a i) (b i)), (Matrix.vandermonde y).det) =
      (Matrix.of (fun i j : Fin n ↦ ∫ z in Ioo (a i) (b i), z^j.val)).det := by
  classical
  let μ (i : Fin n) := (volume : Measure ℝ).restrict (Ioo (a i) (b i))
  rw [volume_pi,Measure.restrict_pi_pi]
  change (∫ y, (Matrix.vandermonde y).det ∂Measure.pi μ) = _
  simp_rw [← det_transpose (Matrix.vandermonde _)]
  rw [← det_transpose (Matrix.of _)]
  simp_rw [det_apply',transpose_apply,Matrix.vandermonde,of_apply]
  have hInt (σ : Equiv.Perm (Fin n)) :
      Integrable (fun y : Fin n → ℝ ↦ (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ)*∏ i : Fin n, y i^(σ i).val)
        (Measure.pi μ) := by
    apply Integrable.const_mul
    apply Integrable.fintype_prod_dep
    intro i
    have hi : IntegrableOn (fun z : ℝ ↦ z^(σ i).val) (Icc (a i) (b i)) volume :=
      (continuous_id.pow _).continuousOn.integrableOn_compact isCompact_Icc
    exact hi.mono_set Ioo_subset_Icc_self
  rw [integral_finsetSum _ (fun σ _ ↦ hInt σ)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul]
  exact congrArg (_ * ·) (integral_fintype_prod_eq_prod (μ := μ) (fun i (z : ℝ) ↦ z^(σ i).val))

/-- For a strictly increasing top row, one integration over its
interlacing lower row replaces the lower Vandermonde by the upper
Vandermonde divided by the factorial of the lower rank. -/
theorem integral_interlacing_vandermonde {n : ℕ} {x : Fin (n+1) → ℝ} (hx : StrictMono x) :
    (∫ y in Set.univ.pi (fun i : Fin n ↦ Ioo (x i.castSucc) (x i.succ)), (Matrix.vandermonde y).det) =
      (Matrix.vandermonde x).det / (n.factorial:ℝ) := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun i j ↦ x i.succ^(j.val+1)-x i.castSucc^(j.val+1))
  let d (j : Fin n) : ℝ := ((j.val:ℝ)+1)⁻¹
  have hI (i : Fin n) : x i.castSucc ≤ x i.succ := (hx Fin.castSucc_lt_succ).le
  rw [integral_vandermonde_eq_integratedColumns _ _]
  have he : Matrix.of (fun i j : Fin n ↦ ∫ z in Ioo (x i.castSucc) (x i.succ), z^j.val) = M*diagonal d := by
    ext i j
    rw [of_apply,mul_diagonal,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le (hI i),
      integral_pow]
    simp only [M,d,of_apply,div_eq_mul_inv]
  rw [he,det_mul,det_diagonal,show M.det = (Matrix.vandermonde x).det from det_vandermonde_successorDifferences x]
  have hProd : (∏ j : Fin n, ((j.val:ℝ)+1)) = (n.factorial:ℝ) := by
    exact_mod_cast ((Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ j+1) n).trans (Finset.prod_range_add_one_eq_factorial n))
  have hd : (∏ j : Fin n, d j) = (n.factorial:ℝ)⁻¹ := by
    change (∏ j : Fin n, ((j.val:ℝ)+1)⁻¹) = _
    rw [Finset.prod_inv_distrib,hProd]
  rw [hd,div_eq_mul_inv]

/-- The strict lower-row region below a given top row. -/
@[expose] def gelfandTsetlinInterlacingRow {n : ℕ} (x : Fin (n+1) → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i ↦ Ioo (x i.castSucc) (x i.succ))

theorem measurableSet_gelfandTsetlinInterlacingRow {n : ℕ} (x : Fin (n+1) → ℝ) :
    MeasurableSet (gelfandTsetlinInterlacingRow x) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

theorem strictMono_of_mem_gelfandTsetlinInterlacingRow {n : ℕ} {x : Fin (n+1) → ℝ}
    {y : Fin n → ℝ} (hy : y ∈ gelfandTsetlinInterlacingRow x) : StrictMono y := by
  cases n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hy₁ := hy i.castSucc (Set.mem_univ _)
      have hy₂ := hy i.succ (Set.mem_univ _)
      have eh : x i.castSucc.succ = x i.succ.castSucc := congrArg x (Fin.succ_castSucc i)
      exact hy₁.2.trans (eh.symm ▸ hy₂.1)

/-- Iterated Lebesgue volume of the strict interlacing rows below a given
top row. The rank-one fiber consists of an empty lower array. -/
@[expose] def gelfandTsetlinFiberVolume : (n : ℕ) → (Fin (n+1) → ℝ) → ℝ
  | 0, _ => 1
  | n+1, x => ∫ y in gelfandTsetlinInterlacingRow x, gelfandTsetlinFiberVolume n y

/-- The hidden Gelfand–Tsetlin fiber has its classical Vandermonde
volume, with a factorial for every lower rank. -/
theorem gelfandTsetlinFiberVolume_eq_vandermonde {n : ℕ} {x : Fin (n+1) → ℝ} (hx : StrictMono x) :
    gelfandTsetlinFiberVolume n x =
      (Matrix.vandermonde x).det / (∏ j ∈ Finset.range (n+1), (j.factorial:ℝ)) := by
  induction n with
  | zero =>
      simp [gelfandTsetlinFiberVolume,Matrix.vandermonde]
  | succ n ih =>
      let C : ℝ := ∏ j ∈ Finset.range (n+1), (j.factorial:ℝ)
      have he : (∫ y in gelfandTsetlinInterlacingRow x, gelfandTsetlinFiberVolume n y) =
          ∫ y in gelfandTsetlinInterlacingRow x, (Matrix.vandermonde y).det/C := by
        apply setIntegral_congr_fun (measurableSet_gelfandTsetlinInterlacingRow x)
        exact fun y hy ↦ ih (strictMono_of_mem_gelfandTsetlinInterlacingRow hy)
      change (∫ y in gelfandTsetlinInterlacingRow x, gelfandTsetlinFiberVolume n y) = _
      rw [he,integral_div]
      change ((∫ y in Set.univ.pi (fun i : Fin (n+1) ↦ Ioo (x i.castSucc) (x i.succ)),
        (Matrix.vandermonde y).det)/C) = _
      rw [integral_interlacing_vandermonde hx,Finset.prod_range_succ]
      simp only [C,div_div]
      rw [mul_comm]

/-- The Vandermonde ratio is the normalized density of the first hidden
row below a strictly ordered visible row. -/
theorem integral_gelfandTsetlinInterlacingRow_density {n : ℕ} {x : Fin (n+1) → ℝ} (hx : StrictMono x) :
    (∫ y in gelfandTsetlinInterlacingRow x,
      (n.factorial:ℝ)*(Matrix.vandermonde y).det/(Matrix.vandermonde x).det) = 1 := by
  have hX : (Matrix.vandermonde x).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  rw [integral_div,integral_const_mul]
  change ((n.factorial:ℝ)*(∫ y in Set.univ.pi (fun i : Fin n ↦ Ioo (x i.castSucc) (x i.succ)),
    (Matrix.vandermonde y).det))/(Matrix.vandermonde x).det = _
  rw [integral_interlacing_vandermonde hx]
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

end HalfSpaceKPZ.Polymer
