import AggarwalHuang.DysonPairLocalAffineIntegral

/-!
# Integrability under the local contour affine substitution
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

theorem intervalIntegrable_dysonPairLocal_affine {u v h : ℝ} (hh : 0 ≤ h)
    (f : ℝ × ℝ → ℂ)
    (hf : Integrable (((Icc (-v) (h-v)) ×ˢ (Icc (-v) (h-v))).indicator f)
      ((volume : Measure ℝ).prod volume)) :
    IntervalIntegrable (fun q : ℝ => ∫ a in (0:ℝ)..h, f (a-v,2*(u-q))) volume
      (u-h/2+v/2) (u+v/2) := by
  let A := -v
  let B := h-v
  have hAB : A ≤ B := by dsimp only [A,B]; linarith only [hh]
  have hJ : MeasurableSet ((Icc A B) ×ˢ (Icc A B)) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable f ((volume.restrict (Icc A B)).prod (volume.restrict (Icc A B))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hf
  let G (r : ℝ) := ∫ Q in A..B, f (Q,r)
  have hG : IntervalIntegrable G volume A B := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hAB enorm_ne_top).mpr
    have h := hFI.integral_prod_right
    change IntegrableOn (fun r : ℝ => ∫ Q in Icc A B, f (Q,r)) (Icc A B) volume at h
    simpa only [G,intervalIntegral.integral_of_le hAB,← integral_Icc_eq_integral_Ioc] using h
  have hComp := (hG.comp_sub_left (2*u)).comp_mul_left (c := 2)
  have hInner (q : ℝ) : (∫ a in (0:ℝ)..h, f (a-v,2*(u-q))) = G (2*u-2*q) := by
    have h := intervalIntegral.integral_comp_sub_right (a := 0) (b := h)
      (fun Q : ℝ => f (Q,2*(u-q))) v
    rw [zero_sub] at h
    have hArg : 2*(u-q) = 2*u-2*q := by ring
    simpa only [G,A,B,hArg] using h
  simp_rw [hInner]
  convert hComp.symm using 1 <;> ring

end
end AggarwalHuang
