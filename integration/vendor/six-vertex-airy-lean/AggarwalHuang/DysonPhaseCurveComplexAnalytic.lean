import AggarwalHuang.DysonPhaseLiftAnalytic

/-! # Full complex real-analyticity of actual affine-phase curves -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem analyticOnNhd_finiteDysonPhase_curve {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hσ : σ ≠ 0)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((σ*q.val:ℝ):ℂ)) :
    AnalyticOnNhd ℝ (positiveCurveExtension W (stieltjesSpectralPoint u v)) (Ioi 0) := by
  let s := stieltjesSpectralPoint u v
  let V := positiveCurveExtension W s
  have hOff (q : Ioi (0:ℝ)) : W q ≠ s := by
    intro he
    have h := hPhase q
    rw [show W q=stieltjesSpectralPoint u v from he] at h
    have hR := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re] at hR
    have hNonzero := mul_ne_zero hσ (ne_of_gt q.property)
    apply hNonzero
    linarith only [hR]
  intro q hq
  have hCont : ContinuousAt V q := (continuousOn_positiveCurveExtension_Ioi W s).continuousAt
    (isOpen_Ioi.mem_nhds hq)
  have hU : 0 < (V q).im := by
    simpa only [V,positiveCurveExtension_of_pos W s hq] using hUpper ⟨q,hq⟩
  have hO : V q ≠ stieltjesSpectralPoint u v := by
    simpa only [V,positiveCurveExtension_of_pos W s hq] using hOff ⟨q,hq⟩
  have hP : ∀ᶠ p in 𝓝 q,finiteDysonPhase t (dysonGraphEdge t x u v) x (V p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x s+(p:ℂ)*(σ:ℂ) := by
    filter_upwards [Ioi_mem_nhds (show 0 < q from hq)] with p hp
    rw [show V p=W ⟨p,hp⟩ from positiveCurveExtension_of_pos W s hp,hPhase]
    simp only [Complex.ofReal_mul,mul_comm,s]
  exact analyticAt_finiteDysonPhase_lift x ht hv hMass hCont hU hO _ (σ:ℂ) hP

end
end AggarwalHuang
