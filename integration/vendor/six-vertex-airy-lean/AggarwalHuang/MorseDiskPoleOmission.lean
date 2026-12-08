import AggarwalHuang.PuncturedUpperHalfPlaneDerivative

/-!
# Pole omission by the quadratic phase variation on a disk

A quadratic phase chart varies by less than its explicit disk budget.
A pole whose phase lies outside that budget is omitted, so the genuine
punctured upper-half-plane derivative estimate applies.
-/
namespace AggarwalHuang
open Set Metric Complex
open scoped ComplexConjugate
noncomputable section

theorem norm_sq_sub_sq_lt_disk_phase_budget {p ζ : ℂ} {R : ℝ}
    (hR : 0 < R) (hζ : ζ ∈ ball p R) :
    ‖ζ^2-p^2‖ < R*(2*‖p‖+R) := by
  have hDist : ‖ζ-p‖ < R := by simpa only [Metric.mem_ball,dist_eq_norm] using hζ
  have hSum : ‖ζ+p‖ ≤ ‖ζ-p‖+2*‖p‖ := by
    calc
      _ = ‖(ζ-p)+(p+p)‖ := by congr 1; ring
      _ ≤ ‖ζ-p‖+‖p+p‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right ((norm_add_le p p).trans_eq (by ring)) _
  have hSumLt : ‖ζ+p‖ < 2*‖p‖+R := by linarith only [hSum,hDist]
  calc
    _ = ‖ζ-p‖*‖ζ+p‖ := by rw [←norm_mul]; congr 1; ring
    _ ≤ R*‖ζ+p‖ := mul_le_mul_of_nonneg_right hDist.le (norm_nonneg _)
    _ < _ := mul_lt_mul_of_pos_left hSumLt hR

/-- The exact quadratic phase identity alone certifies disk omission. -/
theorem quadratic_phase_disk_omits {f Φ : ℂ → ℂ} {p z c κ : ℂ} {R : ℝ}
    (hR : 0 < R) (hκ : κ ≠ 0)
    (hPhase : ∀ ζ ∈ ball p R,Φ (f ζ)=c+κ*ζ^2)
    (hGap : ‖Φ z-Φ (f p)‖ ≥ ‖κ‖*R*(2*‖p‖+R)) :
    ∀ ζ ∈ ball p R,f ζ ≠ z := by
  intro ζ hζ hEq
  have hCenter := hPhase p (mem_ball_self hR)
  have hDiff : Φ z-Φ (f p)=κ*(ζ^2-p^2) := by
    rw [←hEq,hPhase ζ hζ,hCenter]
    ring
  have hStrict := mul_lt_mul_of_pos_left (norm_sq_sub_sq_lt_disk_phase_budget hR hζ)
    (norm_pos_iff.mpr hκ)
  rw [hDiff,norm_mul] at hGap
  nlinarith only [hGap,hStrict]

theorem quadratic_phase_disk_puncturedUpperHalfPlane_derivative_bound
    {f Φ : ℂ → ℂ} {p z c κ : ℂ} {R : ℝ}
    (hR : 0 < R) (hκ : κ ≠ 0) (hf : DifferentiableOn ℂ f (ball p R))
    (hUpper : ∀ ζ ∈ ball p R,0 < (f ζ).im) (hz : 0 < z.im)
    (hPhase : ∀ ζ ∈ ball p R,Φ (f ζ)=c+κ*ζ^2)
    (hGap : ‖Φ z-Φ (f p)‖ ≥ ‖κ‖*R*(2*‖p‖+R)) :
    R*‖deriv f p‖*(2*z.im)/(‖f p-z‖*‖f p-conj z‖) ≤
      2*Real.log (‖f p-conj z‖/‖f p-z‖) :=
  puncturedUpperHalfPlane_derivative_bound hR hf hz hUpper
    (quadratic_phase_disk_omits hR hκ hPhase hGap)

/-- A point within ten chart radii has quadratic disk variation at most
`21ε`; a phase gap of `50ε` therefore supplies the omission margin. -/
theorem quadratic_phase_disk_puncturedUpperHalfPlane_derivative_bound_of_scale
    {f Φ : ℂ → ℂ} {p z c κ : ℂ} {r ε : ℝ}
    (hr : 0 < r) (hκ : κ ≠ 0) (hf : DifferentiableOn ℂ f (ball p r))
    (hUpper : ∀ ζ ∈ ball p r,0 < (f ζ).im) (hz : 0 < z.im)
    (hPhase : ∀ ζ ∈ ball p r,Φ (f ζ)=c+κ*ζ^2)
    (hP : ‖p‖ ≤ 10*r) (hScale : ‖κ‖*r^2=ε)
    (hGap : 50*ε ≤ ‖Φ z-Φ (f p)‖) :
    r*‖deriv f p‖*(2*z.im)/(‖f p-z‖*‖f p-conj z‖) ≤
      2*Real.log (‖f p-conj z‖/‖f p-z‖) := by
  have hε : 0 ≤ ε := by rw [←hScale]; positivity
  have hBound := mul_le_mul_of_nonneg_left
    (show 2*‖p‖+r ≤ 21*r by linarith only [hP])
    (show 0 ≤ ‖κ‖*r by positivity)
  apply quadratic_phase_disk_puncturedUpperHalfPlane_derivative_bound hr hκ hf hUpper hz hPhase
  nlinarith only [hBound,hScale,hGap,hε]

end
end AggarwalHuang
