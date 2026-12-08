import AggarwalHuang.DysonPhaseLiftArc
import AggarwalHuang.PositiveCurveExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Every actual nonsaddle affine phase lift is real analytic -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem analyticAt_finiteDysonPhase_lift {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {W : ℝ → ℂ}
    (hCont : ContinuousAt W r) (hUpper : 0 < (W r).im)
    (hOff : W r ≠ stieltjesSpectralPoint u v) (offset d : ℂ)
    (hPhase : ∀ᶠ q in 𝓝 r,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=offset+(q:ℂ)*d) :
    AnalyticAt ℝ W r := by
  let F := finiteDysonPhase t (dysonGraphEdge t x u v) x
  obtain ⟨G,hG,hSource,-,hTarget,-,-,hAnalytic⟩ :=
    exists_finiteDysonPhase_localInverse x ht hv hMass hUpper hOff
  have hAt : F (W r)=offset+(r:ℂ)*d := hPhase.self_of_nhds
  have hInv : AnalyticAt ℂ G.symm (offset+(r:ℂ)*d) := by
    rw [←hAt]
    exact hAnalytic _ hTarget
  have hLine : AnalyticAt ℝ (fun q : ℝ => offset+(q:ℂ)*d) r :=
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt r).mul analyticAt_const)
  have hLift : AnalyticAt ℝ (fun q : ℝ => G.symm (offset+(q:ℂ)*d)) r :=
    (show AnalyticAt ℝ G.symm (offset+(r:ℂ)*d) from hInv.restrictScalars).comp_of_eq hLine rfl
  have hN : ∀ᶠ q in 𝓝 r,W q ∈ G.source :=
    hCont.preimage_mem_nhds (G.open_source.mem_nhds hSource)
  have hEq : (fun q : ℝ => G.symm (offset+(q:ℂ)*d)) =ᶠ[𝓝 r] W := by
    filter_upwards [hN,hPhase] with q hq hP
    rw [←hP,←hG]
    exact G.left_inv hq
  exact hLift.congr hEq

theorem analyticOnNhd_im_finiteDysonPhase_curve {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hσ : σ ≠ 0)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((σ*q.val:ℝ):ℂ)) :
    AnalyticOnNhd ℝ (fun q => (positiveCurveExtension W (stieltjesSpectralPoint u v) q).im) (Ioi 0) := by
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
  exact (Complex.imCLM.analyticAt (V q)).comp
    (analyticAt_finiteDysonPhase_lift x ht hv hMass hCont hU hO _ (σ:ℂ) hP)

end
end AggarwalHuang
