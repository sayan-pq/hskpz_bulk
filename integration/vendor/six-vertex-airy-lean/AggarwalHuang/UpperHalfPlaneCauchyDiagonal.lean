import AggarwalHuang.ReflectedCauchyDiagonalRegularization

/-! # Regular part of the reflected Cauchy pole in an inverse chart -/

namespace AggarwalHuang

open Complex Metric Set Filter
open scoped ComplexConjugate Topology

noncomputable section
set_option maxHeartbeats 1200000

theorem norm_upperHalfPlane_cauchy_regular_part_le
    {f : ℂ → ℂ} {c w : ℂ} {R L M : ℝ} (hR : 0 < R) (hL : 0 < L) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hUpper : ∀ z ∈ ball c R, 0 < (f z).im)
    (hInj : InjOn f (ball c R)) (hDeriv : deriv f c ≠ 0)
    (hw : w ∈ ball c (R/2)) (hwNe : w ≠ c)
    (hGap : ‖w-c‖ ≤ L * ‖f w-f c‖) (hDist : ‖f w-conj (f c)‖ ≤ M) :
    ‖deriv f w * ((f w-f c)⁻¹ - (f w-conj (f c))⁻¹) - (w-c)⁻¹‖ ≤
      (4/R) * Real.log (2*L*M/R) := by
  let g (z : ℂ) := (f z-f c)/(f z-conj (f c))
  have hc : c ∈ ball c R := mem_ball_self hR
  have hwFull := ball_subset_ball (show R/2 ≤ R by linarith only [hR]) hw
  have hDen (z : ℂ) (hz : z ∈ ball c R) : f z-conj (f c) ≠ 0 := by
    intro he
    have hIm := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.conj_im,Complex.zero_im] at hIm
    linarith only [hIm,hUpper z hz,hUpper c hc]
  have hg := (hf.sub_const (f c)).div (hf.sub_const (conj (f c))) hDen
  have hgD (z : ℂ) (hz : z ∈ ball c R) : HasDerivAt g
      ((deriv f z*(f z-conj (f c))-(f z-f c)*deriv f z)/(f z-conj (f c))^2) z := by
    have hD := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hD.sub_const (f c)).div (hD.sub_const (conj (f c))) (hDen z hz)
  have hZero : g c = 0 := by simp [g]
  have hSimple : deriv g c ≠ 0 := by
    rw [(hgD c hc).deriv,sub_self,zero_mul,sub_zero]
    exact div_ne_zero (mul_ne_zero hDeriv (hDen c hc)) (pow_ne_zero _ (hDen c hc))
  have hNe (z : ℂ) (hz : z ∈ ball c R) (hne : z ≠ c) : f z-f c ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (hInj hz hc he))
  have hNo (z : ℂ) (hz : z ∈ ball c R) (hne : z ≠ c) : g z ≠ 0 :=
    div_ne_zero (hNe z hz hne) (hDen z hz)
  have hUnit (z : ℂ) (hz : z ∈ ball c R) : ‖g z‖ < 1 := by
    dsimp only [g]
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (hDen z hz))).mpr
      (norm_sub_lt_norm_sub_conj_of_im_pos (hUpper z hz) (hUpper c hc))
  have hReg := norm_log_deriv_sub_inv_of_simple_zero hR hg hZero hSimple hNo hUnit hw hwNe
  change ‖deriv g w/g w-(w-c)⁻¹‖ ≤ (4/R)*(-Real.log ((R/2)*‖dslope g c w‖)) at hReg
  have hLogDeriv : deriv g w/g w =
      deriv f w*((f w-f c)⁻¹-(f w-conj (f c))⁻¹) := by
    rw [(hgD w hwFull).deriv]
    dsimp only [g]
    field_simp [hNe w hwFull hwNe,hDen w hwFull]
  rw [hLogDeriv] at hReg
  have hConjNorm : 0 < ‖f w-conj (f c)‖ := norm_pos_iff.mpr (hDen w hwFull)
  have hWNorm : 0 < ‖w-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwNe)
  have hLower : (L*M)⁻¹ ≤ ‖dslope g c w‖ := by
    rw [dslope_of_ne _ hwNe,slope_def_field,hZero,sub_zero]
    dsimp only [g]
    simp only [norm_div]
    rw [←div_mul_eq_div_div_swap,←one_div]
    apply (div_le_div_iff₀ (mul_pos hL hM) (mul_pos hWNorm hConjNorm)).mpr
    calc
      _ = ‖f w-conj (f c)‖ * ‖w-c‖ := by ring
      _ ≤ M * (L*‖f w-f c‖) :=
        mul_le_mul hDist hGap hWNorm.le hM.le
      _ = _ := by ring
  have hLowerPos : 0 < (R/2) * (L*M)⁻¹ := mul_pos (half_pos hR) (inv_pos.mpr (mul_pos hL hM))
  have hLog := Real.log_le_log hLowerPos (mul_le_mul_of_nonneg_left hLower (half_pos hR).le)
  have hIdentity : -Real.log ((R/2) * (L*M)⁻¹) = Real.log (2*L*M/R) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  calc
    _ ≤ (4/R) * (-Real.log (R/2*‖dslope g c w‖)) := hReg
    _ ≤ (4/R) * (-Real.log ((R/2)*(L*M)⁻¹)) :=
      mul_le_mul_of_nonneg_left (neg_le_neg hLog) (by positivity)
    _ = _ := by rw [hIdentity]

end

end AggarwalHuang
