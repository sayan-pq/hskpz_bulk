module

public import HalfSpaceKPZ.Polymer.FredholmFiniteMatrix

/-! # Fredholm matrix bounds for signed count tilts -/

public section

open Matrix Real Unitary
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_unitary_conjugate_real (U : unitary (Matrix ι ι ℝ)) (M : Matrix ι ι ℝ) :
    det (conjStarAlgAut ℝ _ U M) = det M := by
  rw [conjStarAlgAut_apply, det_mul, det_mul]
  calc
    _ = det M * (det (↑U : Matrix ι ι ℝ) * det (star U : Matrix ι ι ℝ)) := by ring
    _ = _ := by
      rw [← det_mul]
      change det M * det ((↑U : Matrix ι ι ℝ) * ((star U : unitary (Matrix ι ι ℝ)) : Matrix ι ι ℝ)) = _
      rw [coe_mul_star_self, det_one, mul_one]

/-- The determinant of a signed scalar perturbation of a positive
contraction is bounded by the exponential of the signed trace. -/
theorem det_one_add_smul_le_exp_trace_of_positiveContraction {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hI : ((1 : Matrix ι ι ℝ)-A).PosSemidef)
    {r : ℝ} (hr : -1 ≤ r) : (1+r • A).det ≤ exp (r*A.trace) := by
  let U := star hA.isHermitian.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  let eig := hA.isHermitian.eigenvalues
  have hFA : F A = diagonal eig := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hI' : F (1-A) = diagonal (fun i ↦ 1-eig i) := by
    rw [map_sub,map_one,hFA,← Matrix.diagonal_one,← Matrix.diagonal_sub]
  have hID : (diagonal (fun i ↦ 1-eig i)).PosSemidef := by
    rw [← hI']
    unfold F
    rw [conjStarAlgAut_apply]
    exact hI.mul_mul_conjTranspose_same _
  have hUp (i : ι) : eig i ≤ 1 :=
    sub_nonneg.mp (by simpa only [diagonal_apply_eq] using hID.diag_nonneg (i := i))
  have hLow (i : ι) : 0 ≤ eig i := hA.eigenvalues_nonneg i
  have hFactor (i : ι) : 0 ≤ 1+r*eig i := by
    nlinarith only [mul_le_mul_of_nonneg_right hr (hLow i),hUp i]
  have hFB : F (1+r • A) = diagonal (fun i ↦ 1+r*eig i) := by
    rw [map_add,map_one,map_smul,hFA]
    ext i j
    by_cases e : i = j
    · subst j
      simp
    · simp [e]
  calc
    _ = (F (1+r • A)).det := (det_unitary_conjugate_real U _).symm
    _ = ∏ i, (1+r*eig i) := by rw [hFB,det_diagonal]
    _ ≤ ∏ i, exp (r*eig i) := Finset.prod_le_prod₀ (fun i _ ↦ hFactor i) fun i _ ↦ by
      simpa only [add_comm] using add_one_le_exp (r*eig i)
    _ = _ := by rw [← exp_sum,← Finset.mul_sum,hA.isHermitian.trace_eq_sum_eigenvalues]; rfl

private theorem exp_le_one_add_two_mul_sq {x : ℝ} (hx : |x| ≤ 2) :
    exp x ≤ 1+x+2*x^2 := by
  let y := x/2
  have hy : |y| ≤ 1 := by
    unfold y
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hy' := abs_le.mp hy
  have hE := Real.norm_exp_sub_one_sub_id_le (x := y) (by simpa only [Real.norm_eq_abs] using hy)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at hE
  have hY : exp y ≤ 1+y+y^2 := by linarith only [(abs_le.mp hE).2]
  have hY₀ : 0 ≤ 1+y+y^2 := (exp_nonneg _).trans hY
  have hY₂ : y^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hY₃ : y^3 ≤ y^2 := by
    have h := mul_le_mul_of_nonneg_left hy'.2 (sq_nonneg y)
    nlinarith only [h]
  have hY₄ : y^4 ≤ y^2 := by
    have h := mul_le_mul_of_nonneg_left hY₂ (sq_nonneg y)
    nlinarith only [h]
  rw [show x = y+y by unfold y; ring, exp_add, ← pow_two]
  exact (pow_le_pow_left₀ (exp_nonneg _) hY 2).trans (by nlinarith only [hY₃,hY₄,sq_nonneg y])

private theorem one_add_bernoulli_exp_le {p θ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hθ : |θ| ≤ 2) :
    1+(exp θ-1)*p ≤ exp (θ*p+2*θ^2*(p*(1-p))) := by
  have h₀ : |-θ*p| ≤ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp₀]
    exact (mul_le_mul_of_nonneg_right hθ hp₀).trans (by linarith)
  have h₁ : |θ*(1-p)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp₁)]
    exact (mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr hp₁)).trans (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul_sq h₀) (sub_nonneg.mpr hp₁)
  have h₃ := mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul_sq h₁) hp₀
  apply le_of_mul_le_mul_left _ (exp_pos (-θ*p))
  rw [← exp_add, show -θ*p+(θ*p+2*θ^2*(p*(1-p))) = 2*θ^2*(p*(1-p)) by ring]
  have he : exp (-θ*p) * (1+(exp θ-1)*p) =
      (1-p)*exp (-θ*p) + p*exp (θ*(1-p)) := by
    rw [show θ*(1-p) = -θ*p+θ by ring, exp_add]
    ring
  rw [he]
  refine (add_le_add h₂ h₃).trans ?_
  calc
    _ = 2*θ^2*(p*(1-p)) + 1 := by ring
    _ ≤ _ := add_one_le_exp _

/-- A centered count tilt is controlled by the trace defect of a
positive contraction. -/
theorem det_one_add_exp_smul_le_variance_trace {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hI : ((1 : Matrix ι ι ℝ)-A).PosSemidef)
    {θ : ℝ} (hθ : |θ| ≤ 2) :
    (1+(exp θ-1) • A).det ≤ exp (θ*A.trace+2*θ^2*(A.trace-(A*A).trace)) := by
  let U := star hA.isHermitian.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  let eig := hA.isHermitian.eigenvalues
  have hFA : F A = diagonal eig := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hI' : F (1-A) = diagonal (fun i ↦ 1-eig i) := by
    rw [map_sub,map_one,hFA,← Matrix.diagonal_one,← Matrix.diagonal_sub]
  have hID : (diagonal (fun i ↦ 1-eig i)).PosSemidef := by
    rw [← hI']
    unfold F
    rw [conjStarAlgAut_apply]
    exact hI.mul_mul_conjTranspose_same _
  have hUp (i : ι) : eig i ≤ 1 :=
    sub_nonneg.mp (by simpa only [diagonal_apply_eq] using hID.diag_nonneg (i := i))
  have hLow (i : ι) : 0 ≤ eig i := hA.eigenvalues_nonneg i
  have hFactor (i : ι) : 0 ≤ 1+(exp θ-1)*eig i := by
    have he : 1+(exp θ-1)*eig i = 1-eig i+exp θ*eig i := by ring
    rw [he]
    exact add_nonneg (sub_nonneg.mpr (hUp i)) (mul_nonneg (exp_nonneg _) (hLow i))
  have hFB : F (1+(exp θ-1) • A) = diagonal (fun i ↦ 1+(exp θ-1)*eig i) := by
    rw [map_add,map_one,map_smul,hFA]
    ext i j
    by_cases e : i = j
    · subst j; simp
    · simp [e]
  have hTraceF (B : Matrix ι ι ℝ) : (F B).trace = B.trace := by
    unfold F
    rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    change (star (↑U : Matrix ι ι ℝ) * (↑U : Matrix ι ι ℝ) * B).trace = _
    rw [coe_star_mul_self, one_mul]
  have hTrA : A.trace = ∑ i, eig i := by
    rw [← hTraceF A, hFA, trace_diagonal]
  have hTrSq : (A*A).trace = ∑ i, eig i * eig i := by
    rw [← hTraceF (A*A), map_mul, hFA, diagonal_mul_diagonal, trace_diagonal]
  calc
    _ = (F (1+(exp θ-1) • A)).det := (det_unitary_conjugate_real U _).symm
    _ = ∏ i, (1+(exp θ-1)*eig i) := by rw [hFB, det_diagonal]
    _ ≤ ∏ i, exp (θ*eig i+2*θ^2*(eig i*(1-eig i))) :=
      Finset.prod_le_prod₀ (fun i _ ↦ hFactor i) fun i _ ↦
        one_add_bernoulli_exp_le (hLow i) (hUp i) hθ
    _ = _ := by
      rw [← exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hTrA, hTrSq,
        ← Finset.sum_sub_distrib]
      simp_rw [mul_sub, mul_one]

end HalfSpaceKPZ.Polymer
