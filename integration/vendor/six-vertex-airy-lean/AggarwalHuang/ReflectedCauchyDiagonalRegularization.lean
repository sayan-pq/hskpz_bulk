import AggarwalHuang.PuncturedUpperHalfPlaneDerivative

/-! # A logarithmic bound after subtracting the diagonal Cauchy pole -/

namespace AggarwalHuang

open Complex Metric Set Filter
open scoped Topology ComplexConjugate

noncomputable section

/-- The quotient by the simple zero is holomorphic and bounded on the whole
disk. Its logarithmic derivative estimates the regular part of the pole. -/
theorem norm_log_deriv_sub_inv_of_simple_zero
    {g : ℂ → ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball c R)) (hZero : g c = 0)
    (hSimple : deriv g c ≠ 0) (hNo : ∀ z ∈ ball c R, z ≠ c → g z ≠ 0)
    (hUnit : ∀ z ∈ ball c R, ‖g z‖ < 1)
    (hw : w ∈ ball c (R/2)) (hwNe : w ≠ c) :
    ‖deriv g w / g w - (w-c)⁻¹‖ ≤
      (4/R) * (-Real.log ((R/2) * ‖dslope g c w‖)) := by
  let α : ℂ := ((R/2:ℝ):ℂ)
  let f : ℂ → ℂ := fun z => α * dslope g c z
  have hwFull := ball_subset_ball (show R/2 ≤ R by linarith only [hR]) hw
  have hf : DifferentiableOn ℂ f (ball c R) :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds c hR)).mpr hg).const_mul α
  have hα : α ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hR).ne'
  have hαNorm : ‖α‖ = R/2 := by
    change ‖((R/2:ℝ):ℂ)‖ = R/2
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hR)]
  have hfNo (z : ℂ) (hz : z ∈ ball c R) : f z ≠ 0 := by
    by_cases he : z = c
    · subst z
      exact mul_ne_zero hα (by simpa only [dslope_same] using hSimple)
    · dsimp only [f]
      rw [dslope_of_ne _ he,slope_def_field,hZero,sub_zero]
      exact mul_ne_zero hα (div_ne_zero (hNo z hz he) (sub_ne_zero.mpr he))
  have hMaps : MapsTo g (ball c R) (ball (g c) 1) := by
    intro z hz
    simpa only [hZero,mem_ball,dist_zero_right] using hUnit z hz
  have hSmall (z : ℂ) (hz : z ∈ ball c R) : ‖f z‖ < 1 := by
    have hSchwarz := Complex.norm_dslope_le_div_of_mapsTo_ball hg
      (hMaps.mono_right Metric.ball_subset_closedBall) hz
    have hMul := mul_le_mul_of_nonneg_left hSchwarz (half_pos hR).le
    change ‖α * dslope g c z‖ < 1
    rw [norm_mul,hαNorm]
    exact hMul.trans_lt (by field_simp; nlinarith only [hR])
  have hSub : ball w (R/2) ⊆ ball c R := by
    intro z hz
    rw [mem_ball] at hw hz ⊢
    linarith only [dist_triangle z w c,hw,hz]
  have hLog := puncturedDisk_logarithmic_derivative_bound (half_pos hR)
    (hf.mono hSub) (fun z hz => hfNo z (hSub hz)) (fun z hz => hSmall z (hSub hz))
  have hEq : f =ᶠ[𝓝 w] fun z => α * (g z/(z-c)) := by
    filter_upwards [isOpen_ne.mem_nhds hwNe] with z hz
    simp only [f,dslope_of_ne _ hz,slope_def_field,hZero,sub_zero]
  have hD := (((hg.differentiableAt (isOpen_ball.mem_nhds hwFull)).hasDerivAt.div
    ((hasDerivAt_id w).sub_const c) (sub_ne_zero.mpr hwNe)).const_mul α).congr_of_eventuallyEq hEq
  have hReg : deriv f w / f w = deriv g w/g w - (w-c)⁻¹ := by
    rw [hD.deriv,show f w = α * (g w/(w-c)) from hEq.self_of_nhds]
    simp only [id_eq,mul_one]
    field_simp [hα,hNo w hwFull hwNe,sub_ne_zero.mpr hwNe]
  have hNorm : ‖f w‖ = (R/2) * ‖dslope g c w‖ := by
    dsimp only [f]
    rw [norm_mul,hαNorm]
  rw [hReg,hNorm,mul_comm (R/2)] at hLog
  calc
    _ ≤ (-2 * Real.log (R/2 * ‖dslope g c w‖))/(R/2) :=
      (le_div_iff₀ (half_pos hR)).mpr hLog
    _ = _ := by ring

end

end AggarwalHuang
