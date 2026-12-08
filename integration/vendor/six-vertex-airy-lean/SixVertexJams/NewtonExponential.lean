import SixVertexJams.NewtonMonomial
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The exponential determinant divided by two Vandermonde factors

The power series in Newton coordinates remains jointly continuous through
all collisions of the endpoint coordinates.
-/

namespace SixVertexJams.Newton

open Matrix Finset Filter Set
open scoped BigOperators Topology

noncomputable section

def exponentialTerm {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) (d : ℕ) (i j : Fin n) : ℝ :=
  (a ^ d * monomialCoeff x d i * monomialCoeff y d j) / (d.factorial : ℝ)

theorem norm_exponentialTerm_le {n : ℕ} {a : ℝ} {x y : Fin n → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (ha : |a| ≤ B) (hx : ∀ i, |x i| ≤ B) (hy : ∀ j, |y j| ≤ B)
    (d : ℕ) (i j : Fin n) :
    ‖exponentialTerm a x y d i j‖ ≤ (B * (B + 1) * (B + 1)) ^ d / (d.factorial : ℝ) := by
  unfold exponentialTerm
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) (abs_monomialCoeff_le hB hx d i)
      (abs_nonneg _) (pow_nonneg hB _)) (abs_monomialCoeff_le hB hy d j) (abs_nonneg _)
      (mul_nonneg (pow_nonneg hB _) (pow_nonneg (by positivity) _))) (by positivity)

theorem summable_exponentialTerm {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) (i j : Fin n) :
    Summable (fun d => exponentialTerm a x y d i j) := by
  let B := ‖(a, x, y)‖
  have hB : 0 ≤ B := norm_nonneg _
  have ha : |a| ≤ B := norm_fst_le (a, x, y)
  have hx (i : Fin n) : |x i| ≤ B := (norm_le_pi_norm _ i).trans
    ((norm_fst_le (x, y)).trans (norm_snd_le (a, x, y)))
  have hy (i : Fin n) : |y i| ≤ B := (norm_le_pi_norm _ i).trans
    ((norm_snd_le (x, y)).trans (norm_snd_le (a, x, y)))
  exact (Real.summable_pow_div_factorial (B * (B + 1) * (B + 1))).of_norm_bounded
    (fun d => norm_exponentialTerm_le hB ha hx hy d i j)

def exponentialMatrix {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑' d : ℕ, exponentialTerm a x y d i j

theorem continuous_exponentialMatrix {n : ℕ} :
    Continuous (fun z : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => exponentialMatrix z.1 z.2.1 z.2.2) := by
  apply continuous_matrix
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro z
  let B := ‖z‖ + 1
  let V := Metric.ball (0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) B
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : ContinuousOn (fun w : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      exponentialMatrix w.1 w.2.1 w.2.2 i j) V := by
    refine continuousOn_tsum ?_ (Real.summable_pow_div_factorial (B * (B + 1) * (B + 1))) ?_
    · intro d
      apply Continuous.continuousOn
      unfold exponentialTerm
      exact (((continuous_fst.pow _).mul ((continuous_monomialCoeff d i).comp
        (continuous_fst.comp continuous_snd))).mul ((continuous_monomialCoeff d j).comp
          (continuous_snd.comp continuous_snd))).div_const _
    · intro d w hw
      have hw' : ‖w‖ ≤ B := by
        change dist w 0 < B at hw
        simpa only [dist_zero_right] using hw.le
      apply norm_exponentialTerm_le hB ((norm_fst_le w).trans hw') _ _ d i j
      · exact fun k => (norm_le_pi_norm _ k).trans
          ((norm_fst_le w.2).trans ((norm_snd_le w).trans hw'))
      · exact fun k => (norm_le_pi_norm _ k).trans
          ((norm_snd_le w.2).trans ((norm_snd_le w).trans hw'))
  exact hC.continuousAt (Metric.isOpen_ball.mem_nhds (by
    change dist z 0 < B
    rw [dist_zero_right]
    unfold B
    linarith))

/-- The matrix of partial exponential sums in the Newton coordinates. -/
def exponentialTruncation {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) (m : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ d ∈ range m, exponentialTerm a x y d i j

theorem tendsto_exponentialTruncation {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    Tendsto (exponentialTruncation a x y) atTop (𝓝 (exponentialMatrix a x y)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact (summable_exponentialTerm a x y i j).hasSum.tendsto_sum_nat

theorem exponentialTruncation_evaluation {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) (m : ℕ) :
    evaluationMatrix x * exponentialTruncation a x y m * (evaluationMatrix y).transpose =
      Matrix.of fun i j => ∑ d ∈ range m, (a * x i * y j) ^ d / (d.factorial : ℝ) := by
  ext i j
  unfold exponentialTruncation
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := range m)]
  apply Finset.sum_congr rfl
  intro d _
  let T (k l : Fin n) :=
    evaluationMatrix x i l * exponentialTerm a x y d l k * evaluationMatrix y j k
  change (∑ k : Fin n, ∑ l : Fin n, T k l) = _
  have hT (k l : Fin n) : T k l =
      (a ^ d / (d.factorial : ℝ)) *
      (monomialCoeff x d l * basisValue x l.val (x i)) *
      (monomialCoeff y d k * basisValue y k.val (y j)) := by
    unfold T exponentialTerm evaluationMatrix
    ring
  simp only [hT]
  let C := a ^ d / (d.factorial : ℝ)
  let X (l : Fin n) := monomialCoeff x d l * basisValue x l.val (x i)
  let Y (k : Fin n) := monomialCoeff y d k * basisValue y k.val (y j)
  change (∑ k, ∑ l, C * X l * Y k) = _
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hx : (∑ l, X l) = x i ^ d := sum_monomialCoeff_mul_basisValue _ _ _
  have hy : (∑ k, Y k) = y j ^ d := sum_monomialCoeff_mul_basisValue _ _ _
  rw [hx, hy, mul_pow, mul_pow]
  unfold C
  ring

theorem exponentialMatrix_evaluation {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    evaluationMatrix x * exponentialMatrix a x y * (evaluationMatrix y).transpose =
      fun i j => Real.exp (a * x i * y j) := by
  have hM := ((tendsto_exponentialTruncation a x y).const_mul (evaluationMatrix x)).mul_const
    (evaluationMatrix y).transpose
  have hE : Tendsto (fun m => fun i j =>
      ∑ d ∈ range m, (a * x i * y j) ^ d / (d.factorial : ℝ)) atTop
      (𝓝 ((fun i j => Real.exp (a * x i * y j)) : Matrix (Fin n) (Fin n) ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let v := a * x i * y j
    have h := (Real.summable_pow_div_factorial v).hasSum.tendsto_sum_nat
    have he : (∑' d, v ^ d / (d.factorial : ℝ)) = Real.exp v := by
      rw [Real.exp_eq_exp_ℝ]
      exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) v).symm
    rw [he] at h
    exact h
  apply tendsto_nhds_unique hM
  exact hE.congr fun m => (exponentialTruncation_evaluation a x y m).symm

theorem det_exponentialMatrix_evaluation {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    (Matrix.vandermonde x).det * (exponentialMatrix a x y).det * (Matrix.vandermonde y).det =
      Matrix.det (of fun i j => Real.exp (a * x i * y j) : Matrix (Fin n) (Fin n) ℝ) := by
  have h := congrArg Matrix.det (exponentialMatrix_evaluation a x y)
  rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_evaluationMatrix, det_evaluationMatrix] at h

end

end SixVertexJams.Newton
