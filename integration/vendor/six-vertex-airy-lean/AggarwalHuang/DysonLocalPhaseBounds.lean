import AggarwalHuang.DysonSaddlePhaseTaylor
import AggarwalHuang.DysonFreeConvolutionPhase

/-! # Quadratic phase size and linear phase-gradient size on a genuine saddle disk -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem im_pos_of_norm_sub_saddle_le_height_fraction {u v R : ℝ}
    (hv : 0 < v) (hR : R ≤ v/400) {w : ℂ}
    (hw : ‖w-stieltjesSpectralPoint u v‖ ≤ R) : 0 < w.im := by
  have hIm := Complex.abs_im_le_norm (w-stieltjesSpectralPoint u v)
  simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hIm
  linarith only [(abs_le.mp hIm).1,hw,hR,hv]

theorem norm_finiteDysonPhase_sub_critical_le_local_square {n : ℕ}
    (x : Fin n → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR : R ≤ v/400)
    {w : ℂ} (hw : ‖w-stieltjesSpectralPoint u v‖ ≤ R) :
    ‖finiteDysonPhase t (dysonGraphEdge t x u v) x w-
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)‖ ≤
        ‖dysonSaddleHessian x u v‖*R^2 := by
  let H := dysonSaddleHessian x u v
  let s := stieltjesSpectralPoint u v
  let U := finiteDysonPhase t (dysonGraphEdge t x u v) x w-
    finiteDysonPhase t (dysonGraphEdge t x u v) x s
  have hLocal : ‖w-s‖ ≤ v/2 := by linarith only [hw,hR,hv]
  have hTail := norm_finiteDysonPhase_sub_quadratic_le x ht hv hMass hLocal
  change ‖U-H*(w-s)^2/2‖ ≤ 3*‖H‖/v*‖w-s‖^3 at hTail
  have hFactor : 3*R/v ≤ 1/2 := (div_le_iff₀ hv).mpr (by linarith only [hR,hv])
  have hTail' : ‖U-H*(w-s)^2/2‖ ≤ ‖H‖*R^2/2 := by
    refine hTail.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 3)
      (by positivity : 0 ≤ 3*‖H‖/v)).trans ?_)
    have h := mul_le_mul_of_nonneg_left hFactor (by positivity : 0 ≤ ‖H‖*R^2)
    convert h using 1 <;> ring
  have hQuad : ‖H*(w-s)^2/2‖ ≤ ‖H‖*R^2/2 := by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hw 2) (norm_nonneg H)) (by norm_num)
  have hTri := norm_add_le (U-H*(w-s)^2/2) (H*(w-s)^2/2)
  rw [sub_add_cancel] at hTri
  change ‖U‖ ≤ ‖H‖*R^2
  linarith only [hTri,hTail',hQuad]

theorem norm_deriv_finiteDysonPhase_le_local_linear {n : ℕ}
    (x : Fin n → ℝ) {t u v R : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hR0 : 0 ≤ R) (hR : R ≤ v/400)
    {w : ℂ} (hw : ‖w-stieltjesSpectralPoint u v‖ ≤ R) :
    ‖deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w‖ ≤
      2*‖dysonSaddleHessian x u v‖*R := by
  let H := dysonSaddleHessian x u v
  let s := stieltjesSpectralPoint u v
  let D := (w-(dysonGraphEdge t x u v:ℂ))/(t:ℂ)+∑ i,(w-(x i:ℂ))⁻¹
  have hUpper := im_pos_of_norm_sub_saddle_le_height_fraction hv hR hw
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hUpper.ne'))
  have hDeriv : deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w=D :=
    (hasDerivAt_finiteDysonPhase x ht (dysonGraphEdge t x u v) w hSlit).deriv
  have hLocal : ‖w-s‖ ≤ v/2 := by linarith only [hw,hR,hv]
  have hError := norm_dysonPhaseDeriv_sub_hessian_le x ht hv hMass hLocal
  change ‖D-H*(w-s)‖ ≤ 3*‖H‖/v*‖w-s‖^2 at hError
  have hFactor : 3*R/v ≤ 1 := (div_le_iff₀ hv).mpr (by linarith only [hR,hv])
  have hError' : ‖D-H*(w-s)‖ ≤ ‖H‖*R := by
    refine hError.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2)
      (by positivity : 0 ≤ 3*‖H‖/v)).trans ?_)
    have h := mul_le_mul_of_nonneg_left hFactor (by positivity : 0 ≤ ‖H‖*R)
    convert h using 1 <;> ring
  have hLinear : ‖H*(w-s)‖ ≤ ‖H‖*R := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg H)
  have hTri := norm_add_le (D-H*(w-s)) (H*(w-s))
  rw [sub_add_cancel] at hTri
  rw [hDeriv]
  change ‖D‖ ≤ 2*‖H‖*R
  linarith only [hTri,hError',hLinear]

end
end AggarwalHuang
