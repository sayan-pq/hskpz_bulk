import SixVertexJams.NewtonExponential
import SixVertexJams.ExponentialChebyshev
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sign of the normalized exponential kernel
-/

namespace SixVertexJams.Newton

open Matrix Finset Filter Set
open scoped BigOperators Topology

noncomputable section

private theorem monomialCoeff_nodes_zero {n : ℕ} (d : ℕ) (i : Fin n) :
    monomialCoeff (fun _ : Fin n => 0) d i = if d = i.val then 1 else 0 := by
  induction d generalizing i with
  | zero =>
    rw [monomialCoeff]
    by_cases e : i.val = 0 <;> simp [e, eq_comm]
  | succ d ih =>
    rw [monomialCoeff, zero_mul, zero_add]
    by_cases h : 0 < i.val
    · rw [dif_pos h, ih]
      change (if d = i.val - 1 then 1 else 0) = _
      have he : d = i.val - 1 ↔ d + 1 = i.val := by omega
      exact if_congr he rfl rfl
    · rw [dif_neg h, if_neg (by omega)]

theorem exponentialMatrix_apply_zero_right {n : ℕ} (a : ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    exponentialMatrix a x (fun _ => 0) i j =
      a ^ j.val * monomialCoeff x j.val i / (j.val.factorial : ℝ) := by
  simp only [exponentialMatrix,Matrix.of_apply]
  rw [tsum_eq_single j.val]
  · simp [exponentialTerm, monomialCoeff_nodes_zero]
  · intro d hd
    simp [exponentialTerm, monomialCoeff_nodes_zero, hd]

theorem det_exponentialMatrix_zero_right {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    (exponentialMatrix a x (fun _ => 0)).det =
      ∏ i : Fin n, a ^ i.val / (i.val.factorial : ℝ) := by
  let A := exponentialMatrix a x (fun _ => 0)
  have hA : A.BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    unfold A
    rw [exponentialMatrix_apply_zero_right, monomialCoeff_eq_zero_of_lt _ _ _ hij,
      mul_zero, zero_div]
  rw [Matrix.det_of_upperTriangular hA]
  apply Finset.prod_congr rfl
  intro i _
  unfold A
  rw [exponentialMatrix_apply_zero_right, monomialCoeff_diag x i.val i rfl, mul_one]

theorem det_exponentialMatrix_zero_right_pos {n : ℕ} {a : ℝ} (ha : 0 < a) (x : Fin n → ℝ) :
    0 < (exponentialMatrix a x (fun _ => 0)).det := by
  rw [det_exponentialMatrix_zero_right]
  exact Finset.prod_pos (fun _ _ => by positivity)

theorem exponentialMatrix_transpose {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    (exponentialMatrix a x y).transpose = exponentialMatrix a y x := by
  ext i j
  unfold exponentialMatrix
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  apply tsum_congr
  intro d
  unfold exponentialTerm
  ring

theorem det_exponentialMatrix_swap {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    (exponentialMatrix a y x).det = (exponentialMatrix a x y).det := by
  rw [← exponentialMatrix_transpose, Matrix.det_transpose]

private theorem det_exponentialMatrix_ne_zero {n : ℕ} {a : ℝ} (ha : 0 < a)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    (exponentialMatrix a x y).det ≠ 0 := by
  intro hz
  have he := det_exponentialMatrix_evaluation a x y
  rw [hz, mul_zero, zero_mul] at he
  exact det_exp_mul_ne_zero (fun i => a * x i) y (fun _ _ hij => mul_lt_mul_of_pos_left (hx hij) ha) hy he.symm

/-- Strict positivity for initially distinct increasing endpoints. -/
theorem det_exponentialMatrix_pos_of_strictMono {n : ℕ} {a : ℝ} (ha : 0 < a)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < (exponentialMatrix a x y).det := by
  let F (s : ℝ) := (exponentialMatrix a x (fun i => s * y i)).det
  have hF : Continuous F := by
    have hC : Continuous (fun s : ℝ => (a, x, fun i => s * y i)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun _ => continuous_id.mul continuous_const))
    exact (continuous_exponentialMatrix.comp hC).matrix_det
  have h0 : 0 < F 0 := by simpa [F] using det_exponentialMatrix_zero_right_pos ha x
  have hPos : ∀ s ∈ Icc (0 : ℝ) 1, F s ≠ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact h.symm ▸ h0.ne'
    exact det_exponentialMatrix_ne_zero ha x _ hx (fun _ _ hij => mul_lt_mul_of_pos_left (hy hij) h)
  by_contra! h
  have h1 : F 1 ≤ 0 := by simpa [F] using h
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hF.continuousOn
    (show 0 ∈ Icc (F 1) (F 0) from ⟨h1, h0.le⟩)
  exact hPos s hs he

/-- Nonnegativity for ordered endpoint vectors, even at collisions. -/
theorem det_exponentialMatrix_nonneg_of_mono {n : ℕ} {a : ℝ} (ha : 0 < a)
    (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y) :
    0 ≤ (exponentialMatrix a x y).det := by
  let xp (s : ℝ) (i : Fin n) := x i + s * (i.val : ℝ)
  let yp (s : ℝ) (i : Fin n) := y i + s * (i.val : ℝ)
  let F (s : ℝ) := (exponentialMatrix a (xp s) (yp s)).det
  have hF : Continuous F := by
    have hC : Continuous (fun s : ℝ => (a, xp s, yp s)) := continuous_const.prodMk
      ((continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)))
    exact (continuous_exponentialMatrix.comp hC).matrix_det
  have h := hF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have H : 0 ≤ F 0 := by
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hS {v : Fin n → ℝ} (hv : Monotone v) : StrictMono (fun i => v i + s * (i.val : ℝ)) := by
      intro i j hij
      have hI : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      exact add_lt_add_of_le_of_lt (hv hij.le) (mul_lt_mul_of_pos_left hI hs')
    exact (det_exponentialMatrix_pos_of_strictMono ha _ _ (hS hx) (hS hy)).le
  simpa [F, xp, yp] using H

end

end SixVertexJams.Newton
