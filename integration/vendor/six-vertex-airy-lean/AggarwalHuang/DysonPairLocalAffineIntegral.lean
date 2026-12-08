import AggarwalHuang.SmallSupportDysonCrossLocalCount

/-!
# Exact affine coordinates for the local Dyson count contour integrals
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

theorem integral_indicator_square_eq_iterated_interval_symm {a b : ℝ} (hab : a ≤ b)
    (f : ℝ × ℝ → ℂ)
    (hf : Integrable (((Icc a b) ×ˢ (Icc a b)).indicator f) ((volume : Measure ℝ).prod volume)) :
    (∫ p : ℝ × ℝ, (((Icc a b) ×ˢ (Icc a b)).indicator f) p ∂((volume : Measure ℝ).prod volume)) =
      ∫ r in a..b, ∫ q in a..b, f (q,r) := by
  have hJ : MeasurableSet ((Icc a b) ×ˢ (Icc a b)) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hf
  rw [integral_indicator hJ,← Measure.prod_restrict,integral_prod_symm f hFI]
  simp_rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]

/-- The upper ascent-segment coordinate and positive descent coordinate have Jacobian
one half in the actual local contour parametrization. -/
theorem integral_dysonPairLocal_affine_eq {u v h : ℝ} (hh : 0 ≤ h) (f : ℝ × ℝ → ℂ)
    (hf : Integrable (((Icc (-v) (h-v)) ×ˢ (Icc (-v) (h-v))).indicator f)
      ((volume : Measure ℝ).prod volume)) :
    (∫ q in (u-h/2+v/2)..(u+v/2), ∫ a in (0:ℝ)..h, f (a-v,2*(u-q))) =
      (1/2:ℝ) • ∫ p : ℝ × ℝ,
        (((Icc (-v) (h-v)) ×ˢ (Icc (-v) (h-v))).indicator f) p
          ∂((volume : Measure ℝ).prod volume) := by
  have hInner (q : ℝ) : (∫ a in (0:ℝ)..h, f (a-v,2*(u-q))) =
      ∫ Q in (-v)..(h-v), f (Q,2*(u-q)) := by
    simpa only [zero_sub] using intervalIntegral.integral_comp_sub_right
      (a := 0) (b := h) (fun Q : ℝ => f (Q,2*(u-q))) v
  simp_rw [hInner]
  let G (R : ℝ) := ∫ Q in (-v)..(h-v), f (Q,R)
  change (∫ q in (u-h/2+v/2)..(u+v/2), G (2*(u-q))) = _
  simp_rw [show ∀ q : ℝ, 2*(u-q) = 2*u-2*q from fun q => by ring]
  rw [intervalIntegral.integral_comp_sub_mul G (by norm_num : (2:ℝ) ≠ 0) (2*u)]
  rw [show 2*u-2*(u+v/2) = -v by ring,
    show 2*u-2*(u-h/2+v/2) = h-v by ring]
  rw [integral_indicator_square_eq_iterated_interval_symm (by linarith only [hh]) f hf]
  norm_num [G]

theorem norm_integral_smallSupport_dysonPairLocalCount_affine_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v ≤ 1/8)
    (hM : dysonHeightMass x u v = criticalCount m) (hNv : 1 ≤ criticalCount m*v^3) :
    ‖∫ q in (u-1/16+v/2)..(u+v/2), ∫ a in (0:ℝ)..(1/8:ℝ),
      dysonPairLocalCountIntegrand (criticalCount m)⁻¹ u v x (a-v,2*(u-q))‖ ≤ 53760*Real.pi := by
  obtain ⟨hI,hB⟩ := norm_integral_smallSupport_dysonPairLocalCount_le hx hu hv hv' hM hNv
  have h := integral_dysonPairLocal_affine_eq (u := u) (v := v)
    (by norm_num : (0:ℝ) ≤ 1/8) (dysonPairLocalCountIntegrand (criticalCount m)⁻¹ u v x) hI
  norm_num only [show (1/8:ℝ)/2 = 1/16 by norm_num] at h
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h' := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 1/2)
  nlinarith only [h']

theorem norm_integral_smallSupport_dysonPairCrossLocalCount_affine_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v ≤ 1/8)
    (hM : dysonHeightMass x u v = criticalCount m) (hNv : 1 ≤ criticalCount m*v^3) :
    ‖∫ q in (u-1/16+v/2)..(u+v/2), ∫ a in (0:ℝ)..(1/8:ℝ),
      dysonPairCrossLocalCountIntegrand (criticalCount m)⁻¹ u v x (a-v,2*(u-q))‖ ≤ 122880*Real.pi := by
  obtain ⟨hI,hB⟩ := norm_integral_smallSupport_dysonPairCrossLocalCount_le hx hu hv hv' hM hNv
  have h := integral_dysonPairLocal_affine_eq (u := u) (v := v)
    (by norm_num : (0:ℝ) ≤ 1/8) (dysonPairCrossLocalCountIntegrand (criticalCount m)⁻¹ u v x) hI
  norm_num only [show (1/8:ℝ)/2 = 1/16 by norm_num] at h
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h' := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 1/2)
  nlinarith only [h']

end
end AggarwalHuang
