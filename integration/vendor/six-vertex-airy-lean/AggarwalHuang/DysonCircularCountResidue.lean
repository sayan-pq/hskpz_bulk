import AggarwalHuang.DysonCircularArcIntegrals

/-!
# The exact count residue for a circular contour crossing a vertical line
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

theorem circle_right_of_vertical_iff {r α u θ : ℝ} (hr : 0 < r)
    (hα : α ∈ Ioo 0 Real.pi) (hu : u = r*Real.cos α)
    (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    u < (circleMap 0 r θ).re ↔ θ ∈ Ioo (-α) α := by
  rw [hu,re_circleMap_zero,mul_lt_mul_iff_of_pos_left hr,← Real.cos_abs θ]
  have hAbs : |θ| ∈ Icc 0 Real.pi := ⟨abs_nonneg _,abs_le.mpr hθ⟩
  have hIff := Real.strictAntiOn_cos.lt_iff_gt (show α ∈ Icc 0 Real.pi from ⟨hα.1.le,hα.2.le⟩) hAbs
  exact hIff.trans (by rw [abs_lt]; rfl)

theorem dysonCircularEnclosingContour_integral_right_cut {r α u : ℝ} (hr : 0 < r)
    (hα : α ∈ Ioo 0 Real.pi) (hu : u = r*Real.cos α) (f : ℂ → ℂ)
    (hf : Continuous (fun θ : ℝ => (circleMap 0 r θ*I)*f (circleMap 0 r θ))) :
    (dysonCircularEnclosingContour hr).integral (fun z => if u < z.re then f z else 0) =
      ∫ θ in -α..α, (circleMap 0 r θ*I)*f (circleMap 0 r θ) := by
  let Z := circleMap (0:ℂ) r
  let g (θ : ℝ) := (Z θ*I)*f (Z θ)
  let h (θ : ℝ) := if u < (Z θ).re then g θ else 0
  have hg : Continuous g := hf
  have hMeas : Measurable h := Measurable.ite
    (measurableSet_lt measurable_const (Complex.continuous_re.comp (continuous_circleMap _ _)).measurable)
    hg.measurable measurable_const
  have hInt : IntervalIntegrable h volume (-Real.pi) Real.pi :=
    (hg.intervalIntegrable _ _).mono_fun hMeas.aestronglyMeasurable
      (ae_of_all _ fun θ => by dsimp only [h]; split_ifs <;> simp)
  have hWeighted : (fun θ : ℝ => (Z θ*I)*(if u < (Z θ).re then f (Z θ) else 0)) = h := by
    funext θ
    dsimp only [h,g]
    split_ifs <;> simp
  have hInt' : IntervalIntegrable (fun θ : ℝ =>
      (circleMap 0 r θ*I)*(if u < (circleMap 0 r θ).re then f (circleMap 0 r θ) else 0))
      volume (-Real.pi) Real.pi := by
    change IntervalIntegrable (fun θ : ℝ =>
      (Z θ*I)*(if u < (Z θ).re then f (Z θ) else 0)) volume (-Real.pi) Real.pi
    rw [hWeighted]
    exact hInt
  have hContour := dysonCircularEnclosingContour_integral_eq hr
    (fun z => if u < z.re then f z else 0) hInt' 
  change _ = ∫ θ in -Real.pi..Real.pi, (Z θ*I)*(if u < (Z θ).re then f (Z θ) else 0) at hContour
  rw [hWeighted] at hContour
  refine hContour.trans ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    intervalIntegral.integral_of_le (by linarith [hα.1] : -α ≤ α)]
  conv_rhs => rw [integral_Ioc_eq_integral_Ioo]
  change (∫ θ in Ioc (-Real.pi) Real.pi, h θ) = ∫ θ in Ioo (-α) α, g θ
  have hCut := setIntegral_eq_of_subset_of_forall_diff_eq_zero (μ := volume) (f := h)
    (s := Ioo (-α) α) (t := Ioc (-Real.pi) Real.pi) measurableSet_Ioc
    (fun θ hθ => ⟨by linarith only [hθ.1,hα.2],by linarith only [hθ.2,hα.2]⟩)
    (fun θ hθ => by
      dsimp only [h]
      rw [if_neg]
      exact fun hBad => hθ.2 ((circle_right_of_vertical_iff hr hα hu ⟨hθ.1.1.le,hθ.1.2⟩).mp hBad))
  refine hCut.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  change (if u < (Z θ).re then g θ else 0) = g θ
  rw [if_pos ((circle_right_of_vertical_iff hr hα hu
    ⟨by linarith only [hθ.1,hα.2],by linarith only [hθ.2,hα.2]⟩).mpr hθ)]

set_option maxHeartbeats 800000 in
theorem dysonCircular_count_residue {m : ℕ} (x : Fin (m+1) → ℝ)
    {t r α : ℝ} (ht : 0 < t) (hr : 0 < r) (hα : α ∈ Ioo 0 Real.pi)
    (hX : ∀ i, |x i| < r) (y : ℝ) :
    let u := r*Real.cos α
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    (dysonCircularEnclosingContour hr).integral
      (fun z => if u < z.re then (F z)⁻¹*deriv F z else 0) =
        (((2*(finiteDysonPhase t y x (circleMap 0 r α)).im:ℝ):ℂ)*I) := by
  intro u F
  have hNe (θ : ℝ) : F (circleMap 0 r θ) ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i hEq
    have hNorm : ‖circleMap (0:ℂ) r θ‖ = r := by simp [abs_of_pos hr]
    rw [hEq,Complex.norm_real,Real.norm_eq_abs] at hNorm
    exact (hX i).ne hNorm
  have hCont : Continuous (fun θ : ℝ => (circleMap 0 r θ*I)*
      ((F (circleMap 0 r θ))⁻¹*deriv F (circleMap 0 r θ))) := by
    have hZ := continuous_circleMap (0:ℂ) r
    exact (hZ.mul continuous_const).mul
      ((((differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.comp hZ).inv₀ hNe).mul
        ((continuous_gaussianInverseHeatIntegrand_deriv _ _ _).comp hZ))
  rw [dysonCircularEnclosingContour_integral_right_cut hr hα rfl _ hCont]
  exact integral_circle_rightArc_phase_residue x ht hr hα hX y

end

end AggarwalHuang
