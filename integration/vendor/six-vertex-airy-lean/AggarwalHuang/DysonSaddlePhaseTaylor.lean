import AggarwalHuang.DysonGeneralSaddleInverse

/-!
# Relative quadratic Taylor control of the actual logarithmic Dyson phase
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem norm_finiteDysonPhase_sub_quadratic_le {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    {w : ℂ} (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/2) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    let H := dysonSaddleHessian x u v
    ‖finiteDysonPhase t y x w-finiteDysonPhase t y x s-H*(w-s)^2/2‖ ≤
      3*‖H‖/v*‖w-s‖^3 := by
  intro s y H
  let δ := w-s
  let D (z : ℂ) := (z-(y:ℂ))/(t:ℂ)+∑ i, (z-(x i:ℂ))⁻¹
  let W (r : ℝ) := s+(r:ℂ)*δ
  let R (r : ℝ) := finiteDysonPhase t y x (W r)-finiteDysonPhase t y x s-
    H*δ^2*(r:ℂ)^2/2
  have hW (r : ℝ) : HasDerivAt W δ r := by
    unfold W
    simpa only [id_eq,Complex.ofReal_one,one_mul] using
      ((hasDerivAt_id r).ofReal_comp.mul_const δ).const_add s
  have hDist (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ‖W r-s‖ = r*‖δ‖ := by
    rw [show W r-s = (r:ℂ)*δ by dsimp only [W]; ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1]
  have hLocal (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ‖W r-s‖ ≤ v/2 := by
    rw [hDist r hr]
    exact (mul_le_of_le_one_left (norm_nonneg δ) hr.2).trans hw
  have hPos (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : 0 < (W r).im := by
    have h := Complex.abs_im_le_norm (W r-s)
    rw [Complex.sub_im,show s.im = v by simp [s]] at h
    have h' := (abs_le.mp h).1
    linarith only [h',hLocal r hr,hv]
  have hDeriv (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt R (δ*(D (W r)-H*(W r-s))) r := by
    have hSlit (i : Fin n) : W r-(x i:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using (hPos r hr).ne'))
    have hP := ((hasDerivAt_finiteDysonPhase x ht y (W r) hSlit).scomp r (hW r)).sub_const
      (finiteDysonPhase t y x s)
    have hQ := ((((hasDerivAt_id r).ofReal_comp.pow 2).const_mul (H*δ^2)).div_const 2)
    convert hP.sub hQ using 1
    · rfl
    · simp only [Complex.ofReal_one,Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq,smul_eq_mul]
      dsimp only [D,W]
      ring
  have hBound (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      ‖δ*(D (W r)-H*(W r-s))‖ ≤ 3*‖H‖/v*‖δ‖^3 := by
    have h := norm_dysonPhaseDeriv_sub_hessian_le x ht hv hMass (hLocal r hr)
    change ‖D (W r)-H*(W r-s)‖ ≤ 3*‖H‖/v*‖W r-s‖^2 at h
    rw [hDist r hr] at h
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left h (norm_nonneg δ)).trans
    have hrSq : r^2 ≤ 1 := by nlinarith only [hr.1,hr.2]
    have h := mul_le_mul_of_nonneg_left hrSq
      (show 0 ≤ 3*‖H‖/v*‖δ‖^3 by positivity)
    nlinarith only [h]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hDeriv r hr).hasDerivWithinAt) hBound (convex_Icc (0:ℝ) 1)
    (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  simpa only [R,W,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,add_zero,
    one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,mul_zero,zero_div,
    sub_self,sub_zero,Real.norm_eq_abs,sub_zero,abs_one,mul_one,
    show s+δ = w by dsimp only [δ]; ring] using h

end
end AggarwalHuang
