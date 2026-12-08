import AggarwalHuang.HeatMomentPencil
import Mathlib.Topology.Instances.Matrix

/-!
# Signs of the Gaussian half-line pencil at its endpoints
-/

namespace AggarwalHuang

open Matrix Set Polynomial
open SixVertexJams.Dyson

noncomputable section

private theorem positive_endpoint_of_nonzero_on_unit {f : ℝ → ℝ} (hf : Continuous f)
    (h₀ : 0 < f 0) (hNe : ∀ u ∈ Icc (0:ℝ) 1, f u ≠ 0) : 0 < f 1 := by
  by_contra! h
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨h,h₀.le⟩)
  exact hNe u hu hu'

private theorem det_sub_scalar_ne_zero_outside_open {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hR : ∀ a : ℝ, D.charpoly.IsRoot a → a ∈ Ioo 0 1)
    {a : ℝ} (ha : a ∉ Ioo 0 1) : (D-Matrix.scalar _ a).det ≠ 0 := by
  intro h
  apply ha
  apply hR
  change D.charpoly.eval a = 0
  rw [Matrix.eval_charpoly,← neg_sub,Matrix.det_neg,h,mul_zero]

/-- If every real eigenvalue is strictly between zero and one, then
both endpoint determinants have positive sign. -/
theorem det_and_det_one_sub_pos_of_real_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hR : ∀ a : ℝ, D.charpoly.IsRoot a → a ∈ Ioo 0 1) :
    0 < D.det ∧ 0 < (1-D).det := by
  let I : Matrix ι ι ℝ := 1
  let f (u : ℝ) := (((1-u) • I)+u • D).det
  let g (u : ℝ) := (I-u • D).det
  have hf : Continuous f := by unfold f I; fun_prop
  have hg : Continuous g := by unfold g I; fun_prop
  have h₀f : 0 < f 0 := by simp [f,I]
  have h₀g : 0 < g 0 := by simp [g,I]
  have hNf (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : f u ≠ 0 := by
    by_cases huz : u=0
    · rw [huz]
      exact h₀f.ne'
    let a := -((1-u)/u)
    have ha : a ∉ Ioo 0 1 := by
      have h : a ≤ 0 := neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hu.2) hu.1)
      exact fun ha => (not_lt_of_ge h) ha.1
    have hEq : ((1-u) • I)+u • D = u • (D-Matrix.scalar _ a) := by
      have hA : u*a = -(1-u) := by unfold a; field_simp
      rw [smul_sub,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,smul_smul,hA,neg_smul,
        sub_neg_eq_add,add_comm]
    unfold f
    rw [hEq,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ huz) (det_sub_scalar_ne_zero_outside_open D hR ha)
  have hNg (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : g u ≠ 0 := by
    by_cases huz : u=0
    · rw [huz]
      exact h₀g.ne'
    let a := 1/u
    have ha : a ∉ Ioo 0 1 := by
      have h : 1 ≤ a := (le_div_iff₀ (lt_of_le_of_ne hu.1 (Ne.symm huz))).mpr (by simpa using hu.2)
      exact fun ha => (not_lt_of_ge h) ha.2
    have hEq : I-u • D = u • (Matrix.scalar _ a-D) := by
      have hA : u*a = 1 := by unfold a; field_simp
      rw [smul_sub,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,smul_smul,hA,one_smul]
    unfold g
    rw [hEq,Matrix.det_smul,← neg_sub,Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ huz)
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (det_sub_scalar_ne_zero_outside_open D hR ha))
  exact ⟨by simpa [f,I] using positive_endpoint_of_nonzero_on_unit hf h₀f hNf,
    by simpa [g,I] using positive_endpoint_of_nonzero_on_unit hg h₀g hNg⟩

theorem heatHalflineMomentPolynomial_endpoints {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ) :
    0 < (heatHalflineMomentPolynomial t x s).eval 0 ∧
      0 < (-1:ℝ)^n*(heatHalflineMomentPolynomial t x s).eval 1 := by
  let D := dysonCountCompression t x s
  let M := dysonMomentMatrix t x
  have hM : 0 < M.det := by rw [det_dysonMomentMatrix]; exact det_vandermonde_pos hx
  have hD := det_and_det_one_sub_pos_of_real_roots D (fun a ha => (dysonCountCompression_real_root ht hx s a ha).1)
  constructor
  · rw [heatHalflineMomentPolynomial,eval_mul,eval_C,Matrix.eval_charpoly]
    change 0 < (-1:ℝ)^n*M.det*(Matrix.scalar _ (0:ℝ)-D).det
    rw [map_zero,zero_sub,Matrix.det_neg,Fintype.card_fin]
    rw [mul_assoc,mul_left_comm M.det,← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
    exact mul_pos hM hD.1
  · rw [heatHalflineMomentPolynomial,eval_mul,eval_C,Matrix.eval_charpoly]
    change 0 < (-1:ℝ)^n*((-1:ℝ)^n*M.det*((Matrix.scalar _ (1:ℝ)-D).det))
    rw [map_one,← mul_assoc,← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
    exact mul_pos hM hD.2

end
end AggarwalHuang
