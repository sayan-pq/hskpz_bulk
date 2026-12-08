import AggarwalHuang.StieltjesBoundaryQuantitativeCore
import AggarwalHuang.DysonMorseBoundaryCoreParameter
import AggarwalHuang.DysonMidquantileSharpHeight
import AggarwalHuang.DysonHalfPhaseMorseScale

/-!
# Explicit observation radii for the arbitrary-source Morse core

The actual contour stays within the core on an explicit interval about the
observation. At half-integer phase, its width has a source-independent
polynomial lower bound.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem dysonMorse_boundary_quantitative_core_interval {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) :
    let E := dysonGraphEdge t x u v
    let δ := v^3/(16000*t*(m+1:ℝ))
    0 < δ ∧ ∀ r ∈ Icc (E-δ) (E+δ),
      ‖stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) r-
          ((u:ℂ)+(v:ℂ)*I)‖ ≤ v/8000 := by
  intro E δ
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨hδ,?_⟩
  intro r hr
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let hμ := dysonEmpiricalLaw_ne_zero x
  let hτ := mul_pos ht (criticalCount_pos m)
  let W := stieltjesBoundaryObservationPath μ hμ hτ
  have hAt : W E=(u:ℂ)+(v:ℂ)*I := stieltjesSubordination_at_dysonSaddle x ht hv hMass
  have hPos : 0 < (W E).im := by rw [hAt]; simpa using hv
  have hM : μ.real univ=1 := by simp [μ]
  have hDist : |r-E| ≤ (W E).im^3/(16000*(t*(m+1:ℝ))*μ.real univ) := by
    rw [hAt,hM]
    have h : |r-E| ≤ δ := abs_le.mpr ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
    simpa only [δ,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero,mul_assoc] using h
  have h := (stieltjesBoundaryObservation_quantitative_core μ hμ hτ hPos hDist).2
  change ‖W r-W E‖ ≤ (W E).im/8000 at h
  rw [hAt] at h
  simpa only [hAt,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero] using h

theorem sqrt_time_div_count_le_dysonMorse_core_radius {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)).im=
      Real.pi*((k:ℝ)+1/2)) :
    Real.sqrt t/(128000*(m+1:ℝ)) ≤ v^3/(16000*t*(m+1:ℝ)) := by
  have hHeight := sqrt_time_div_two_lt_dysonSaddle_height x ht hv hMass k hPhase
  have hCube : (Real.sqrt t/2)^3 ≤ v^3 := by gcongr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hSqrt := Real.sq_sqrt ht.le
  have hMul := mul_le_mul_of_nonneg_right hCube (by positivity : 0 ≤ 128000*(m+1:ℝ))
  rw [←hSqrt]
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (Real.sqrt_nonneg t)]
  nlinarith only [hMul]

theorem dysonMorse_boundary_halfPhase_core_interval {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)).im=
      Real.pi*((k:ℝ)+1/2)) :
    let E := dysonGraphEdge t x u v
    let δ := Real.sqrt t/(128000*(m+1:ℝ))
    ∀ r ∈ Icc (E-δ) (E+δ),
      ‖stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ)
        (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) r-
          ((u:ℂ)+(v:ℂ)*I)‖ ≤ v/8000 := by
  intro E δ r hr
  have hRad := sqrt_time_div_count_le_dysonMorse_core_radius x ht hv hMass k hPhase
  apply (dysonMorse_boundary_quantitative_core_interval x ht hv hMass).2 r
  exact ⟨by linarith only [hr.1,hRad],by linarith only [hr.2,hRad]⟩

theorem dyson_midquantile_boundary_core_interval {m : ℕ}
    (x : Fin (m+1) → ℝ) {t : ℝ} (ht : 0 < t) (i : Fin (m+1)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    let q := upperTailQuantile (fun s => ν.real (Ici s)) (((i.val:ℝ)+1/2)/criticalCount m)
    let w := stieltjesSubordination μ hμ hτ (q:ℂ)
    let δ := Real.sqrt t/(128000*(m+1:ℝ))
    ∀ r ∈ Icc (q-δ) (q+δ),
      ‖stieltjesBoundaryObservationPath μ hμ hτ r-w‖ ≤ w.im/8000 := by
  intro μ hμ hτ ν q w δ
  obtain ⟨hPos,hMass,hEdge,hPhase⟩ := dyson_midquantile_saddle_data x ht i
  have h := dysonMorse_boundary_halfPhase_core_interval x ht hPos hMass i.val hPhase
  rw [hEdge] at h
  simpa only [Complex.re_add_im] using h

end
end AggarwalHuang
