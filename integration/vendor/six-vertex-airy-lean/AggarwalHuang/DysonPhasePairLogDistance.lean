import AggarwalHuang.DysonCircularPhaseResidue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Phase differences and logarithmic separation of steep contours
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem norm_finiteDysonPhase_deriv_le_on_upper_ball {n : ℕ} (x : Fin n → ℝ)
    {t E R h : ℝ} (ht : 0 < t) (hh : 0 < h) (hE : |E| ≤ R)
    {z : ℂ} (hz : ‖z‖ ≤ R) (hzIm : h ≤ z.im) :
    ‖deriv (finiteDysonPhase t E x) z‖ ≤ 2*R/t+(n:ℝ)/h := by
  have hUpper : 0 < z.im := hh.trans_le hzIm
  have hSlit (i : Fin n) : z-(x i:ℂ) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hUpper.ne'
  rw [(hasDerivAt_finiteDysonPhase x ht E z hSlit).deriv]
  have hFirst : ‖(z-(E:ℂ))/(t:ℂ)‖ ≤ 2*R/t := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    apply div_le_div_of_nonneg_right _ ht.le
    have h := norm_sub_le z (E:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    linarith only [h,hz,hE]
  have hEach (i : Fin n) : ‖(z-(x i:ℂ))⁻¹‖ ≤ h⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ hh
    have h := Complex.im_le_norm (z-(x i:ℂ))
    have hIm : z.im ≤ ‖z-(x i:ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using h
    exact hzIm.trans hIm
  have hSum : ‖∑ i : Fin n, (z-(x i:ℂ))⁻¹‖ ≤ (n:ℝ)/h := by
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEach i)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv] using h
  exact (norm_add_le _ _).trans (add_le_add hFirst hSum)

theorem norm_finiteDysonPhase_sub_le_on_upper_ball {n : ℕ} (x : Fin n → ℝ)
    {t E R h : ℝ} (ht : 0 < t) (hh : 0 < h) (hE : |E| ≤ R)
    {w z : ℂ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hwIm : h ≤ w.im) (hzIm : h ≤ z.im) :
    ‖finiteDysonPhase t E x w-finiteDysonPhase t E x z‖ ≤
      (2*R/t+(n:ℝ)/h)*‖w-z‖ := by
  let S : Set ℂ := Metric.closedBall 0 R ∩ Complex.im ⁻¹' Ici h
  have hS : Convex ℝ S := (convex_closedBall (0:ℂ) R).inter
    ((convex_Ici h).linear_preimage Complex.imCLM.toLinearMap)
  have hMem {a : ℂ} : a ∈ S ↔ ‖a‖ ≤ R ∧ h ≤ a.im := by
    simp only [S,mem_inter_iff,Metric.mem_closedBall,dist_zero_right,mem_preimage,mem_Ici]
  have hDiff (a : ℂ) (ha : a ∈ S) : DifferentiableAt ℂ (finiteDysonPhase t E x) a := by
    apply (hasDerivAt_finiteDysonPhase x ht E a _).differentiableAt
    intro i
    apply Complex.mem_slitPlane_iff.mpr
    right
    have hPos := hh.trans_le (hMem.mp ha).2
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hPos.ne'
  exact hS.norm_image_sub_le_of_norm_deriv_le hDiff
    (fun a ha => norm_finiteDysonPhase_deriv_le_on_upper_ball x ht hh hE
      (hMem.mp ha).1 (hMem.mp ha).2) (hMem.mpr ⟨hz,hzIm⟩) (hMem.mpr ⟨hw,hwIm⟩)

theorem dyson_steep_pair_phase_distance_bound {n : ℕ} (x : Fin n → ℝ)
    {t E R h q r : ℝ} (ht : 0 < t) (hh : 0 < h) (hE : |E| ≤ R)
    {w z : ℂ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hwIm : h ≤ w.im) (hzIm : h ≤ z.im) (hqr : 0 ≤ q+r)
    {a : ℂ} (hW : finiteDysonPhase t E x w=a-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=a+(r:ℂ)) :
    q+r ≤ (2*R/t+(n:ℝ)/h)*‖w-z‖ ∧ ‖w-z‖ ≤ 2*R := by
  have h := norm_finiteDysonPhase_sub_le_on_upper_ball x ht hh hE hw hz hwIm hzIm
  have hDiff : finiteDysonPhase t E x w-finiteDysonPhase t E x z = -((q+r:ℝ):ℂ) := by
    rw [hW,hZ]
    push_cast
    ring
  rw [hDiff,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hqr] at h
  exact ⟨h,(norm_sub_le w z).trans (by linarith only [hw,hz])⟩

theorem dyson_steep_pair_log_distance_bound {n : ℕ} (x : Fin n → ℝ)
    {t E R h q r : ℝ} (ht : 0 < t) (hR : 0 < R) (hh : 0 < h) (hE : |E| ≤ R)
    {w z : ℂ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hwIm : h ≤ w.im) (hzIm : h ≤ z.im) (hqr : 0 < q+r)
    {a : ℂ} (hW : finiteDysonPhase t E x w=a-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=a+(r:ℂ)) :
    0 < ‖w-z‖ ∧
      -Real.log ‖w-z‖ ≤ Real.log (2*R/t+(n:ℝ)/h)-Real.log (q+r) ∧
      Real.log ‖w-z‖ ≤ Real.log (2*R) := by
  obtain ⟨hDiff,hNorm⟩ := dyson_steep_pair_phase_distance_bound x ht hh hE hw hz hwIm hzIm hqr.le hW hZ
  have hL : 0 < 2*R/t+(n:ℝ)/h :=
    add_pos_of_pos_of_nonneg (div_pos (mul_pos (by norm_num) hR) ht)
      (div_nonneg (Nat.cast_nonneg n) hh.le)
  have hDist : 0 < ‖w-z‖ := by
    by_contra! hZero
    have hZero' := le_antisymm hZero (norm_nonneg (w-z))
    rw [hZero',mul_zero] at hDiff
    exact hqr.not_ge hDiff
  have hLog := Real.log_le_log hqr hDiff
  rw [Real.log_mul hL.ne' hDist.ne'] at hLog
  exact ⟨hDist,by linarith only [hLog],Real.log_le_log hDist hNorm⟩

end

end AggarwalHuang
