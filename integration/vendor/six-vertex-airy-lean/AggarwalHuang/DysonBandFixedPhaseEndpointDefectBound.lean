import AggarwalHuang.DysonBandAscentTailDefectBound

/-! # A true small cutoff endpoint has a uniformly bounded full finite-arm defect -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_band_fixed_phase_endpoint_defect_le_fiftySix {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (D : VerticalGraph) (hReflection : ∀ y,D.path (-y)=conj (D.path y))
    (hSaddle : D.path v=stieltjesSpectralPoint u v) :
    let ε := (P^2)⁻¹
    let r := Real.sqrt (2*ε/‖dysonSaddleHessian x u v‖)
    ∀ (hb : 256*ε ≤ b),
      (∀ q ∈ Icc ε b,(positiveCurveExtension W (stieltjesSpectralPoint u v) q).re <
        (D.path (positiveCurveExtension W (stieltjesSpectralPoint u v) q).im).re) →
      ∀ z : ℂ,0 < z.im → ‖z-stieltjesSpectralPoint u v‖ ≤ 4*r →
      z ∉ positiveCurveExtension W (stieltjesSpectralPoint u v) '' Icc ε b →
      ‖nativeReflectedSimplePoleLogDefect
        (dysonGlobalAscentArc x ht hv hMass W hUpper hPhase
          (show 0 < ε from inv_pos.mpr (sq_pos_of_pos (by linarith only [hP])))
          (show ε ≤ b from (show ε ≤ 256*ε from by
            have hε0 : 0 ≤ ε := inv_nonneg.mpr (sq_nonneg P)
            linarith only [hε0]).trans hb)) z‖ ≤ 56 := by
  intro ε r hb hLeft z hzUpper hz hNo
  let H := ‖dysonSaddleHessian x u v‖
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hε) hH)
  have hKR : H*r^2=2*ε := by
    have hSq := Real.sq_sqrt (show 0 ≤ 2*ε/H from by positivity)
    change r^2=2*ε/H at hSq
    rw [hSq]
    field_simp [hH.ne']
  have hBand' : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2 := lt_of_le_of_lt hBand (by norm_num)
  have hMorse := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand'.le
  have hRR : r^2 ≤ 10*ε*v^2 := by
    have h := mul_le_mul_of_nonneg_right hMorse (sq_nonneg r)
    have h' := congrArg (fun y : ℝ => y*v^2) hKR
    dsimp only [H] at h'
    nlinarith only [h,h']
  have hBudget : 10*(3200:ℝ)^2*ε ≤ 1 := by
    dsimp only [ε]
    rw [←div_eq_mul_inv]
    apply (div_le_one (sq_pos_of_pos hP0)).mpr
    nlinarith only [sq_nonneg (P-1000000),hP]
  have hSmall : 8*r ≤ v/400 := by
    have h₁ := mul_le_mul_of_nonneg_right hBudget (sq_nonneg v)
    have h₂ := mul_le_mul_of_nonneg_right hRR (sq_nonneg (3200:ℝ))
    have hSq : (3200*r)^2 ≤ v^2 := by nlinarith only [h₁,h₂]
    have hLe := (sq_le_sq₀ (by positivity : 0 ≤ 3200*r) hv.le).mp hSq
    linarith only [hLe]
  have hCut : 2*H*(8*r)^2 ≤ 256*ε := by nlinarith only [hKR]
  exact dyson_band_ascent_tail_reflected_defect_le_fiftySix x ht hv hMass k hBand hP W hUpper hPhase
    hε (by linarith only [hε]) hb le_rfl D hReflection hSaddle hLeft
    (by positivity : 0 < 8*r) hSmall hCut hzUpper (by linarith only [hz]) hNo

end
end AggarwalHuang
