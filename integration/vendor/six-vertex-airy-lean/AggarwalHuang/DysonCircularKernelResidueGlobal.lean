import AggarwalHuang.DysonCircularKernelResidue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Circular two-saddle kernel residues for every vertical line

The proper circular cut is the existing two-endpoint residue.  Cuts to the
right of the circle are empty, and cuts to its left integrate an entire
function over the full closed contour.  At tangency the missing endpoint
does not affect either arc integral.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000

private theorem contour_integral_congr_interior {a b : ℝ} (hab : a ≤ b)
    (Γ : DysonEnclosingContour a b) {f g : ℂ → ℂ}
    (hL : ∀ q ∈ Ioo a b, f (Γ.lower.path q) = g (Γ.lower.path q))
    (hU : ∀ q ∈ Ioo a b, f (Γ.upper.path q) = g (Γ.upper.path q)) :
    Γ.integral f = Γ.integral g := by
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral DysonContourArc.integral
  congr 1
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ q : ℝ ∂volume, q ≠ b by rw [ae_iff]; simp] with q hb
    intro hq
    rw [uIoc_of_le hab] at hq
    rw [hL q ⟨hq.1, lt_of_le_of_ne hq.2 hb⟩]
  · apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ q : ℝ ∂volume, q ≠ b by rw [ae_iff]; simp] with q hb
    intro hq
    rw [uIoc_of_le hab] at hq
    rw [hU q ⟨hq.1, lt_of_le_of_ne hq.2 hb⟩]

private theorem circle_upper_re_gt_left {r q : ℝ} (hr : 0 < r)
    (hq : q ∈ Ioo (-r) r) : -r < ((dysonCircularUpperArc r).path q).re := by
  have hAngle : dysonCircularAngle r q ∈ Ioo 0 Real.pi := by
    constructor
    · exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hq.2)) (by positivity)
    · apply (div_lt_iff₀ (by positivity : 0 < 2*r)).mpr
      have h := mul_lt_mul_of_pos_left hq.1 Real.pi_pos
      nlinarith only [h]
  have hCos := Real.strictAntiOn_cos
    (show dysonCircularAngle r q ∈ Icc 0 Real.pi from ⟨hAngle.1.le,hAngle.2.le⟩)
    (show Real.pi ∈ Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) hAngle.2
  change -r < (circleMap 0 r (dysonCircularAngle r q)).re
  rw [re_circleMap_zero]
  rw [Real.cos_pi] at hCos
  nlinarith only [mul_lt_mul_of_pos_left hCos hr]

theorem dysonCircularEnclosingContour_integral_right_cut_eq_zero_of_left
    {r u : ℝ} (hr : 0 < r) (hu : u ≤ -r) {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) :
    (dysonCircularEnclosingContour hr).integral
      (fun w => if u < w.re then P w else 0) = 0 := by
  let Γ := dysonCircularEnclosingContour hr
  have hEq : Γ.integral (fun w => if u < w.re then P w else 0) = Γ.integral P := by
    apply contour_integral_congr_interior (by linarith only [hr]) Γ
    · intro q hq
      have hRe : -r < (Γ.lower.path q).re := by
        change -r < (conj ((dysonCircularUpperArc r).path q)).re
        rw [Complex.conj_re]
        exact circle_upper_re_gt_left hr hq
      exact if_pos (hu.trans_lt hRe)
    · intro q hq
      exact if_pos (hu.trans_lt (circle_upper_re_gt_left hr hq))
  rw [hEq]
  exact dysonTwoArcIntegral_eq_zero_of_differentiable (by linarith only [hr]) Γ.lower Γ.upper
    (Γ.lower_start.trans Γ.upper_start.symm) (Γ.lower_end.trans Γ.upper_end.symm) hP

theorem dysonCircularEnclosingContour_integral_right_cut_eq_zero_of_right
    {r u : ℝ} (hr : 0 < r) (hu : r ≤ u) (P : ℂ → ℂ) :
    (dysonCircularEnclosingContour hr).integral
      (fun w => if u < w.re then P w else 0) = 0 := by
  let Γ := dysonCircularEnclosingContour hr
  have hEq : Γ.integral (fun w => if u < w.re then P w else 0) = Γ.integral (fun _ => 0) := by
    apply Γ.integral_congr (by linarith only [hr])
    · rintro _ ⟨q,hq,rfl⟩
      exact if_neg (not_lt.mpr ((Γ.lower_re_le q hq).trans hu))
    · rintro _ ⟨q,hq,rfl⟩
      exact if_neg (not_lt.mpr ((Γ.upper_re_le q hq).trans hu))
  rw [hEq]
  simp [DysonEnclosingContour.integral,dysonTwoArcIntegral,DysonContourArc.integral]

theorem norm_dysonCircular_twoSaddle_phase_residue_le_global {m : ℕ} (x : Fin (m+1) → ℝ)
    {t r u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hr : 0<r)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hY : dysonGraphEdge t x u₁ v₁≠dysonGraphEdge t x u₂ v₂) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
      (dysonCircularEnclosingContour hr).integral (fun w => if u₁<w.re then
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0)‖≤2*t/|y₂-y₁| := by
  intro y₁ y₂
  by_cases hRight : r ≤ u₁
  · rw [dysonCircularEnclosingContour_integral_right_cut_eq_zero_of_right hr hRight]
    simp only [mul_zero,norm_zero]
    positivity
  by_cases hLeft : u₁ ≤ -r
  · have hP : Differentiable ℂ (fun w =>
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w)) := by
      simp_rw [finiteDysonPhase_sub_observations x ht.ne']
      fun_prop
    rw [dysonCircularEnclosingContour_integral_right_cut_eq_zero_of_left hr hLeft hP]
    simp only [mul_zero,norm_zero]
    positivity
  have hRatio : -1 < u₁/r ∧ u₁/r < 1 := by
    constructor
    · apply (lt_div_iff₀ hr).mpr
      linarith only [not_le.mp hLeft]
    · exact (div_lt_one hr).mpr (not_le.mp hRight)
  let α := Real.arccos (u₁/r)
  have hα : α ∈ Ioo 0 Real.pi := by
    constructor
    · exact Real.arccos_pos.mpr hRatio.2
    · have h := Real.strictAntiOn_arccos
        (show (-1:ℝ) ∈ Icc (-1) 1 by norm_num)
        (show u₁/r ∈ Icc (-1) 1 from ⟨hRatio.1.le,hRatio.2.le⟩) hRatio.1
      simpa only [Real.arccos_neg_one] using h
  have hu₁ : u₁=r*Real.cos α := by
    rw [Real.cos_arccos hRatio.1.le hRatio.2.le]
    field_simp
  exact norm_dysonCircular_twoSaddle_phase_residue_le x ht hr hα hu₁ hv₁ hv₂ hMass₁ hMass₂ hY

theorem norm_dysonCircular_twoSaddle_kernelResidue_le_global {m : ℕ} (x : Fin (m+1) → ℝ)
    {t r u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hr : 0<r)
    (hX : ∀ i, |x i|<r) (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hY : dysonGraphEdge t x u₁ v₁≠dysonGraphEdge t x u₂ v₂) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
    let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
    let R := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
      (dysonCircularEnclosingContour hr).integral (fun w => if u₁<w.re then Fy w/Fz w else 0)
    ‖R‖≤2*t/|y₂-y₁| ∧ ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)*R‖≤1/|y₂-y₁| := by
  intro y₁ y₂ Fy Fz R
  let Γ := dysonCircularEnclosingContour hr
  have hInside (i : Fin (m+1)) : x i∈Ioo (-r) r := abs_lt.mp (hX i)
  have hab : -r<r := by linarith only [hr]
  have hNoL (i : Fin (m+1)) : (x i:ℂ)∉Γ.lower.path '' Icc (-r) r :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hNoU (i : Fin (m+1)) : (x i:ℂ)∉Γ.upper.path '' Icc (-r) r :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hEq {S : Set ℂ} (hNo : ∀ i, (x i:ℂ)∉S) (w : ℂ) (hw : w∈S) :
      (if u₁<w.re then Fy w/Fz w else 0)=
      (if u₁<w.re then Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0) := by
    split_ifs
    · have hn (i : Fin (m+1)) : w≠(x i:ℂ) := fun he => hNo i (he ▸ hw)
      rw [Complex.exp_sub,exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₁ w hn,
        exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₂ w hn]
    · rfl
  have hInt := Γ.integral_congr hab.le (hEq hNoL) (hEq hNoU)
  have hR : ‖R‖≤2*t/|y₂-y₁| := by
    unfold R
    change ‖dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*Γ.integral _‖≤_
    rw [hInt]
    exact norm_dysonCircular_twoSaddle_phase_residue_le_global x ht hr hv₁ hv₂ hMass₁ hMass₂ hY
  refine ⟨hR,?_⟩
  have hNorm : ‖((((2*Real.pi*t:ℝ):ℂ)*I)⁻¹)‖=(2*Real.pi*t)⁻¹ := by
    rw [norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_of_pos (by positivity : 0<2*Real.pi*t)]
  rw [norm_mul,hNorm]
  have hPi : Real.pi⁻¹≤1 := inv_le_one_of_one_le₀ (by nlinarith only [Real.pi_gt_three])
  calc
    _ ≤ (2*Real.pi*t)⁻¹*(2*t/|y₂-y₁|) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = Real.pi⁻¹*(1/|y₂-y₁|) := by
      field_simp [Real.pi_ne_zero,ht.ne',abs_ne_zero.mpr (sub_ne_zero.mpr hY.symm)]
    _ ≤ 1*(1/|y₂-y₁|) := mul_le_mul_of_nonneg_right hPi (by positivity)
    _ = _ := one_mul _

end
end AggarwalHuang
