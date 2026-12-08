import AggarwalHuang.DysonCircularEnclosingContour

/-!
# Angular integral formulas for circular enclosing contours
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval ComplexConjugate

noncomputable section

theorem dysonCircularUpperArc_integral_eq {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ) :
    (dysonCircularUpperArc r).integral f =
      ∫ θ in Real.pi..0, (circleMap 0 r θ*I)*f (circleMap 0 r θ) := by
  let c := -(Real.pi/(2*r))
  let d := Real.pi/2
  have hAngle (q : ℝ) : dysonCircularAngle r q = c*q+d := by
    dsimp only [dysonCircularAngle,c,d]
    field_simp [hr.ne']
    ring
  have hStart : c*(-r)+d = Real.pi := by
    dsimp only [c,d]
    field_simp [hr.ne']
    ring
  have hEnd : c*r+d = 0 := by
    dsimp only [c,d]
    field_simp [hr.ne']
    ring
  have h := intervalIntegral.smul_integral_comp_mul_add
    (fun θ : ℝ => (circleMap 0 r θ*I)*f (circleMap 0 r θ)) (a := -r) (b := r) c d
  rw [hStart,hEnd] at h
  unfold DysonContourArc.integral dysonCircularUpperArc
  simp only [hAngle]
  calc
    _ = c • ∫ q in -r..r, (circleMap 0 r (c*q+d)*I)*f (circleMap 0 r (c*q+d)) := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro q _
      simp only [real_smul,smul_eq_mul]
      ring
    _ = _ := h

theorem dysonCircularLowerArc_integral_eq {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ) :
    ((dysonCircularUpperArc r).conjugate).integral f =
      ∫ θ in -Real.pi..0, (circleMap 0 r θ*I)*f (circleMap 0 r θ) := by
  let c := Real.pi/(2*r)
  let d := -Real.pi/2
  have hAngle (q : ℝ) : -dysonCircularAngle r q = c*q+d := by
    dsimp only [dysonCircularAngle,c,d]
    field_simp [hr.ne']
    ring
  have hStart : c*(-r)+d = -Real.pi := by
    dsimp only [c,d]
    field_simp [hr.ne']
    ring
  have hEnd : c*r+d = 0 := by
    dsimp only [c,d]
    field_simp [hr.ne']
    ring
  have h := intervalIntegral.smul_integral_comp_mul_add
    (fun θ : ℝ => (circleMap 0 r θ*I)*f (circleMap 0 r θ)) (a := -r) (b := r) c d
  rw [hStart,hEnd] at h
  unfold DysonContourArc.integral DysonContourArc.conjugate dysonCircularUpperArc
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,← circleMap_zero_neg,hAngle]
  calc
    _ = c • ∫ q in -r..r, (circleMap 0 r (c*q+d)*I)*f (circleMap 0 r (c*q+d)) := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro q _
      simp only [real_smul,smul_eq_mul,c]
      push_cast
      ring
    _ = _ := h

theorem dysonCircularEnclosingContour_integral_eq {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ)
    (hf : IntervalIntegrable (fun θ : ℝ => (circleMap 0 r θ*I)*f (circleMap 0 r θ))
      volume (-Real.pi) Real.pi) :
    (dysonCircularEnclosingContour hr).integral f =
      ∫ θ in -Real.pi..Real.pi, (circleMap 0 r θ*I)*f (circleMap 0 r θ) := by
  change ((dysonCircularUpperArc r).conjugate).integral f-(dysonCircularUpperArc r).integral f = _
  rw [dysonCircularLowerArc_integral_eq hr,dysonCircularUpperArc_integral_eq hr,
    intervalIntegral.integral_symm (a := 0) (b := Real.pi),sub_neg_eq_add]
  apply intervalIntegral.integral_add_adjacent_intervals
  · exact hf.mono_set (by
      rw [uIcc_of_le (neg_nonpos.mpr Real.pi_pos.le),uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi)]
      intro θ hθ
      exact ⟨hθ.1,hθ.2.trans Real.pi_pos.le⟩)
  · exact hf.mono_set (by
      rw [uIcc_of_le Real.pi_pos.le,uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi)]
      intro θ hθ
      exact ⟨(neg_nonpos.mpr Real.pi_pos.le).trans hθ.1,hθ.2⟩)

end

end AggarwalHuang
