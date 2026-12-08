import AggarwalHuang.DysonMorseComplementSteepBranches
import AggarwalHuang.PositiveCurveExtension

/-! # Actual velocities of globally continued steep phase curves -/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem steep_positiveCurveExtension_ne_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) (t E σ : ℝ) (hσ : σ ≠ 0) (s : ℂ)
    (W : C(Ioi (0:ℝ),ℂ))
    (hPhase : ∀ q,finiteDysonPhase t E x (W q)=finiteDysonPhase t E x s+(q.val:ℂ)*(σ:ℂ))
    {q : ℝ} (hq : 0 < q) : positiveCurveExtension W s q ≠ s := by
  rw [positiveCurveExtension_of_pos W s hq]
  intro he
  have h := congrArg Complex.re (hPhase ⟨q,hq⟩)
  rw [he] at h
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
  exact mul_ne_zero hq.ne' hσ (by linarith only [h])

theorem hasDerivAt_positiveCurveExtension_of_steepPhase {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hσ : σ ≠ 0)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    {q : ℝ} (hq : 0 < q) :
    let s := stieltjesSpectralPoint u v
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    HasDerivAt (positiveCurveExtension W s)
      ((σ:ℂ)*(deriv Φ (positiveCurveExtension W s q))⁻¹) q := by
  intro s Φ
  have hCont := (continuousOn_positiveCurveExtension_Ioi W s).continuousAt (Ioi_mem_nhds hq)
  apply hasDerivAt_finiteDysonPhase_lift x ht hv hMass hCont
    (by simpa only [positiveCurveExtension_of_pos W s hq] using hUpper ⟨q,hq⟩)
    (steep_positiveCurveExtension_ne_saddle x t _ σ hσ s W hPhase hq) (Φ s) (σ:ℂ)
  filter_upwards [Ioi_mem_nhds hq] with r hr
  rw [positiveCurveExtension_of_pos W s (show 0 < r from hr)]
  exact hPhase ⟨r,hr⟩

theorem continuousOn_positiveCurveExtension_steep_velocity {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hσ : σ ≠ 0)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ)) :
    let s := stieltjesSpectralPoint u v
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    ContinuousOn (fun q : ℝ => (σ:ℂ)*(deriv Φ (positiveCurveExtension W s q))⁻¹) (Ioi 0) := by
  intro s Φ
  have hCont := continuousOn_positiveCurveExtension_Ioi W s
  have hRange : ∀ q ∈ Ioi (0:ℝ),0 < (positiveCurveExtension W s q).im := by
    intro q hq
    simpa only [positiveCurveExtension_of_pos W s hq] using hUpper ⟨q,hq⟩
  have hDF := continuousOn_deriv_finiteDysonPhase_upper x ht (dysonGraphEdge t x u v)
  apply continuousOn_const.mul ((hDF.comp hCont hRange).inv₀ ?_)
  intro q hq
  exact deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass (hRange q hq)
    (steep_positiveCurveExtension_ne_saddle x t _ σ hσ s W hPhase hq)

end
end AggarwalHuang
