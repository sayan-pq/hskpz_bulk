import AggarwalHuang.DysonSquareRootKernelBound
import AggarwalHuang.DeformedDysonProjection

/-!
# Finite deformed Dyson correlation densities in Airy units
-/

namespace AggarwalHuang

open Complex Filter Matrix MeasureTheory Set SixVertexJams.Airy
open scoped Topology

noncomputable section

def dysonAiryNormalizedKernel {n : ℕ} (x : Fin n → ℝ)
    (T b E h ell u v : ℝ) : ℝ :=
  ell*(dysonScaledCenteredKernel x T b E h (ell*u) (ell*v)).re

theorem continuous_dysonAiryNormalizedKernel {n : ℕ} (x : Fin n → ℝ)
    (T b E h ell : ℝ) : Continuous (fun uv : ℝ × ℝ =>
      dysonAiryNormalizedKernel x T b E h ell uv.1 uv.2) := by
  have hPhase : Continuous (fun y : ℝ => finiteDysonPhase T y x b) := by
    unfold finiteDysonPhase
    exact (by fun_prop : Continuous (fun y : ℝ => ((b:ℂ)-(y:ℂ))^2/((2*T:ℝ):ℂ))).add
      continuous_const
  have hKernel : Continuous (fun uv : ℝ × ℝ => dysonDeformedKernel T x uv.1 uv.2) := by
    simp only [dysonDeformedKernel_eq_dual_sum]
    apply continuous_finsetSum
    intro i _
    have hHeat : Continuous (fun y : ℝ => SixVertexJams.Dyson.heatDensity T (y-x i)) := by
      unfold SixVertexJams.Dyson.heatDensity
      fun_prop
    have hDual : Continuous (dysonDualPolynomial T x i) := by
      unfold dysonDualPolynomial
      fun_prop
    exact (hDual.comp continuous_fst).mul (hHeat.comp continuous_snd)
  unfold dysonAiryNormalizedKernel dysonScaledCenteredKernel
  fun_prop

theorem ofReal_re_finiteDysonPhase_right {n : ℕ} (x : Fin n → ℝ) (T y b : ℝ)
    (hRight : ∀ i, x i < b) :
    (((finiteDysonPhase T y x b).re : ℝ) : ℂ) = finiteDysonPhase T y x b := by
  have hIm : (finiteDysonPhase T y x b).im = 0 := by
    have hEq : ((b:ℂ)-(y:ℂ))^2/((2*T:ℝ):ℂ) =
        (((b-y)^2/(2*T):ℝ):ℂ) := by push_cast; ring
    rw [finiteDysonPhase,hEq,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [← ofReal_sub,← Complex.ofReal_log (sub_nonneg.mpr (hRight i).le),ofReal_im]
  exact Complex.ext (by simp) (by simp [hIm])

theorem dysonAiryNormalizedKernel_eq_gauge {n : ℕ} (x : Fin n → ℝ)
    (T b E h ell u v : ℝ) (hRight : ∀ i, x i < b) :
    let s := T/h*ell
    let γ (y : ℝ) := Real.exp (-(finiteDysonPhase T (E+s*y) x b).re)
    dysonAiryNormalizedKernel x T b E h ell u v =
      γ u*(s*dysonDeformedKernel T x (E+s*u) (E+s*v))*(γ v)⁻¹ := by
  intro s γ
  unfold dysonAiryNormalizedKernel dysonScaledCenteredKernel
  have hu : E+T/h*(ell*u) = E+s*u := by dsimp only [s]; ring
  have hv : E+T/h*(ell*v) = E+s*v := by dsimp only [s]; ring
  dsimp only
  rw [hu,hv,← ofReal_re_finiteDysonPhase_right x T (E+s*u) b hRight,
    ← ofReal_re_finiteDysonPhase_right x T (E+s*v) b hRight,
    ← Complex.ofReal_neg,← Complex.ofReal_exp,← Complex.ofReal_exp,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  dsimp only [γ,s]
  rw [← Real.exp_neg,neg_neg]
  ring

theorem abs_det_le_of_row_bound {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i j, |A i j| ≤ D*w i) :
    |A.det| ≤ (Real.sqrt k*D)^k * ∏ i, w i := by
  let M : Matrix (Fin k) (Fin k) ℝ := fun i j => A i j/w i
  have hM (i j : Fin k) : |M i j| ≤ D := by
    change |A i j/w i| ≤ D
    rw [abs_div,abs_of_pos (hw i),div_le_iff₀ (hw i)]
    exact h i j
  have hEq : A = Matrix.diagonal w * M := by
    ext i j
    rw [Matrix.diagonal_mul]
    change A i j = w i * (A i j / w i)
    field_simp [(hw i).ne']
  rw [hEq,Matrix.det_mul,Matrix.det_diagonal,abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => (hw i).le),mul_comm]
  have hDet : |M.det| ≤ (Real.sqrt k*D)^k := by
    simpa using abs_det_le_of_product_bound M (fun _ => (1:ℝ)) (fun _ => one_pos) hD
      (fun i j => by simpa using hM i j)
  exact mul_le_mul_of_nonneg_right hDet
    (Finset.prod_nonneg fun i _ => (hw i).le)

theorem det_dysonAiryNormalizedKernel_eq {n k : ℕ} (x : Fin n → ℝ)
    (T b E h ell : ℝ) (hRight : ∀ i, x i < b) (z : Fin k → ℝ) :
    let s := T/h*ell
    (Matrix.of fun i j => dysonAiryNormalizedKernel x T b E h ell (z i) (z j)).det =
      s^k*(Matrix.of fun i j => dysonDeformedKernel T x (E+s*z i) (E+s*z j)).det := by
  intro s
  let γ (i : Fin k) := Real.exp (-(finiteDysonPhase T (E+s*z i) x b).re)
  let K := Matrix.of fun i j : Fin k => dysonDeformedKernel T x (E+s*z i) (E+s*z j)
  have hEq : (Matrix.of fun i j => dysonAiryNormalizedKernel x T b E h ell (z i) (z j)) =
      diagonal γ * (s • K) * diagonal (fun i => (γ i)⁻¹) := by
    ext i j
    simp only [Matrix.of_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,γ,K]
    exact dysonAiryNormalizedKernel_eq_gauge x T b E h ell (z i) (z j) hRight
  rw [hEq,det_mul,det_mul,det_diagonal,det_diagonal,det_smul,Fintype.card_fin]
  rw [mul_comm (∏ i, γ i) _,mul_assoc,← Finset.prod_mul_distrib]
  have hγ (i : Fin k) : γ i*(γ i)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
  simp only [hγ,Finset.prod_const_one,mul_one,K]

end

end AggarwalHuang
