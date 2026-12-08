import AggarwalHuang.DysonGeneralSaddleInverse
import AggarwalHuang.DysonMidquantileHeightBound

/-!
# Polynomial conditioning of every empirical mid-quantile saddle
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dysonHeightMass_sq_le_count_mul_massSq {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    (dysonHeightMass x u v)^2 ≤ (n:ℝ)*dysonHeightMassSq x u v := by
  simpa only [dysonHeightMass,dysonHeightMassSq,one_mul,one_pow,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,inv_pow] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
      (fun i => (dysonDistanceSq (u-x i) v)⁻¹)

theorem dysonSaddleHessian_eq_second_derivative {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    let s := (u:ℂ)+(v:ℂ)*I
    dysonSaddleHessian x u v = (t:ℂ)⁻¹-∑ i, ((s-(x i:ℂ))^2)⁻¹ := by
  intro s
  let y := dysonGraphEdge t x u v
  have hSi (i : Fin n) : s ≠ (x i:ℂ) := by
    intro he
    have him := congrArg Complex.im he
    exact hv.ne' (by simpa only [s,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add] using him)
  have hSum := HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) =>
    ((hasDerivAt_id s).sub_const (x i:ℂ)).inv (sub_ne_zero.mpr (hSi i)))
  have hD := (((hasDerivAt_id s).sub_const (y:ℂ)).div_const (t:ℂ)).add hSum
  have hS := hasDerivAt_dysonPhaseDeriv_at_saddle x ht hv hMass
  dsimp only at hS
  have hEq := hS.unique hD
  simpa only [id_eq,one_div,one_mul,neg_div,← Finset.sum_neg_distrib,sub_eq_add_neg] using hEq

theorem norm_dysonSaddleHessian_le {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    ‖dysonSaddleHessian x u v‖ ≤ 2/t := by
  let s := (u:ℂ)+(v:ℂ)*I
  have hEach (i : Fin n) : ‖((s-(x i:ℂ))^2)⁻¹‖ =
      (dysonDistanceSq (u-x i) v)⁻¹ := by
    rw [norm_inv,norm_pow,Complex.sq_norm,Complex.normSq_apply]
    simp [s,dysonDistanceSq,pow_two]
  rw [dysonSaddleHessian_eq_second_derivative x ht hv hMass]
  apply (norm_sub_le _ _).trans
  have hSum : ‖∑ i, ((s-(x i:ℂ))^2)⁻¹‖ ≤ t⁻¹ := by
    apply (norm_sum_le _ _).trans
    simpa only [hEach,dysonHeightMass] using le_of_eq hMass
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg ht.le]
  change t⁻¹+‖∑ i, ((s-(x i:ℂ))^2)⁻¹‖ ≤ 2/t
  rw [div_eq_mul_inv]
  linarith only [hSum]

/-- The phase Hessian has an explicit positive real part, even for sources with
large gaps or clusters. -/
theorem count_time_sq_mul_re_dysonSaddleHessian_ge {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    2*v^2 ≤ (n:ℝ)*t^2*(dysonSaddleHessian x u v).re := by
  have hCS := dysonHeightMass_sq_le_count_mul_massSq x u v
  rw [hMass] at hCS
  have h := mul_le_mul_of_nonneg_left hCS (show 0 ≤ 2*v^2*t^2 by positivity)
  rw [dysonSaddleHessian_re]
  have he : (t⁻¹)^2*t^2 = 1 := by field_simp
  nlinarith only [h,he]

/-- At half-integer phase levels the steep angle is polynomially separated from
degeneracy, independently of the source diameter and of positive time. -/
theorem norm_dysonSaddleHessian_le_count_cubed_re {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x
      ((u:ℂ)+(v:ℂ)*I)).im = Real.pi*((k:ℝ)+1/2)) :
    ‖dysonSaddleHessian x u v‖ ≤
      9*(n:ℝ)^3*(dysonSaddleHessian x u v).re := by
  have hN : 0 < (n:ℝ) := by
    have hNat : 0 < n := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α := Fin n))
    exact_mod_cast hNat
  have hHeight := sqrt_time_div_count_le_dysonSaddle_height x ht hv hMass k hPhase
  have hHeight' := (div_le_iff₀ (by positivity : 0 < 3*(n:ℝ))).mp hHeight
  have hSq : t ≤ 9*(n:ℝ)^2*v^2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg t) (by positivity : 0 ≤ v*(3*(n:ℝ)))).mpr hHeight'
    rw [Real.sq_sqrt ht.le] at h
    nlinarith only [h]
  have hRe := count_time_sq_mul_re_dysonSaddleHessian_ge x ht hv hMass
  have hMultiply := mul_le_mul_of_nonneg_left hRe (show 0 ≤ 9*(n:ℝ)^2 by positivity)
  have hLower : 2 ≤ 9*(n:ℝ)^3*t*(dysonSaddleHessian x u v).re := by
    apply (mul_le_mul_iff_left₀ ht).mp
    nlinarith only [hSq,hMultiply]
  have hUpper := norm_dysonSaddleHessian_le x ht hv hMass
  have hUpper' := (le_div_iff₀ ht).mp hUpper
  apply (mul_le_mul_iff_left₀ ht).mp
  nlinarith only [hLower,hUpper']

end
end AggarwalHuang
