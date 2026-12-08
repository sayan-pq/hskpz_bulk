import AggarwalHuang.DysonPhaseLiftAnalytic
import AggarwalHuang.DysonHeightGraphExistence
import AggarwalHuang.DysonGeneralSaddleLinearization
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Both pairs of vertical cap lines can be chosen distinct arbitrarily far out -/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section
set_option maxHeartbeats 1600000

theorem analyticAt_dyson_quadratic_phase_lift {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (S : ℝ → ℂ) (hCont : ContinuousAt S r)
    (hUpper : 0 < (S r).im) (hr : r ≠ 0)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ)) : AnalyticAt ℝ S r := by
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  let d : ℂ := ((‖dysonSaddleHessian x u v‖/2:ℝ):ℂ)
  let L (p : ℝ) : ℂ := Φ s + d*(p:ℂ)^2
  have hP (p : ℝ) : Φ (S p) = L p := by
    have hp := hPhase p
    change Φ (S p)=Φ s+((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ) at hp
    rw [hp]
    dsimp only [L,d]
    push_cast
    ring
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hOff : S r ≠ s := by
    intro he
    have h := hPhase r
    change Φ (S r)=Φ s+((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ) at h
    rw [he] at h
    have hZero := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re] at hZero
    have hPos := div_pos (mul_pos hH (sq_pos_of_ne_zero hr)) (by norm_num : (0:ℝ) < 2)
    linarith only [hPos,hZero]
  obtain ⟨G,hG,hSource,-,hTarget,-,-,hAnalytic⟩ :=
    exists_finiteDysonPhase_localInverse x ht hv hMass hUpper hOff
  have hAt : Φ (S r) = L r := hP r
  have hInv : AnalyticAt ℂ G.symm (L r) := by rw [←hAt]; exact hAnalytic _ hTarget
  have hLine : AnalyticAt ℝ L r := analyticAt_const.add
    (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt r).pow 2))
  have hF : AnalyticAt ℝ (fun p => G.symm (L p)) r :=
    (show AnalyticAt ℝ G.symm (L r) from hInv.restrictScalars).comp_of_eq hLine rfl
  apply hF.congr
  filter_upwards [hCont.preimage_mem_nhds (G.open_source.mem_nhds hSource)] with p hp
  change (G:ℂ → ℂ)=Φ at hG
  rw [←hP p,←hG]
  exact G.left_inv hp

theorem frequently_distinct_dyson_radial_cap_coordinates {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ p, 0 < (S₁ p).im) (hUpper₂ : ∀ p, 0 < (S₂ p).im)
    (hPhase₁ : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p) =
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ)) :
    ∃ᶠ T : ℝ in atTop, (S₁ (-T)).re ≠ (S₂ (-T)).re ∧ (S₁ T).re ≠ (S₂ T).re := by
  have hu : u₁ ≠ u₂ := by
    intro he
    subst u₂
    have hV : v₁=v₂ := (strictAntiOn_dysonHeightMass_height x u₁).injOn hv₁ hv₂
      (hMass₁.trans hMass₂.symm)
    subst v₂
    exact hObs rfl
  let D (p : ℝ) : ℝ := (S₁ p).re-(S₂ p).re
  let F (p : ℝ) : ℝ := D (-p)*D p
  have hDCont : Continuous D := (Complex.continuous_re.comp hS₁).sub (Complex.continuous_re.comp hS₂)
  have hFCont : Continuous F := (hDCont.comp continuous_neg).mul hDCont
  have hD (p : ℝ) (hp : p ≠ 0) : AnalyticAt ℝ D p := by
    exact (Complex.reCLM.analyticAt (S₁ p) |>.comp
      (analyticAt_dyson_quadratic_phase_lift x ht hv₁ hMass₁ S₁ hS₁.continuousAt (hUpper₁ p) hp hPhase₁)).sub
        (Complex.reCLM.analyticAt (S₂ p) |>.comp
          (analyticAt_dyson_quadratic_phase_lift x ht hv₂ hMass₂ S₂ hS₂.continuousAt (hUpper₂ p) hp hPhase₂))
  have hAn : AnalyticOnNhd ℝ F (Ioi (0:ℝ)) := by
    intro p hp
    have hp' : 0 < p := hp
    exact ((hD (-p) (neg_ne_zero.mpr hp'.ne')).comp (analyticAt_id.neg)).mul (hD p hp'.ne')
  suffices h : ∃ᶠ p : ℝ in atTop, F p ≠ 0 by
    apply h.mono
    intro p hp
    simpa only [F,D,mul_ne_zero_iff,sub_ne_zero] using hp
  by_contra hNot
  have hZero : ∀ᶠ p : ℝ in atTop, F p = 0 := by simpa only [not_frequently,not_ne_iff] using hNot
  obtain ⟨b,hb⟩ := eventually_atTop.mp hZero
  let p₀ := max 0 b+1
  have h₀ : p₀ ∈ Ioi (0:ℝ) := by
    change 0 < max 0 b+1
    linarith only [le_max_left (0:ℝ) b]
  have hB : b < p₀ := by dsimp only [p₀]; linarith only [le_max_right (0:ℝ) b]
  have hN : ∀ᶠ p : ℝ in 𝓝 p₀, b < p := Ioi_mem_nhds hB
  have hEvent : F =ᶠ[𝓝 p₀] (0:ℝ → ℝ) := hN.mono fun p hp => hb p hp.le
  have hAll := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ioi (0:ℝ)).isPreconnected h₀ hEvent
  have hIoi : ∀ᶠ p : ℝ in 𝓝[>] (0:ℝ),p ∈ Ioi 0 := self_mem_nhdsWithin
  have hLim : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hIoi.mono (fun p hp => (hAll hp).symm))
  have hF0 : F 0 = 0 := tendsto_nhds_unique hFCont.continuousAt.continuousWithinAt hLim
  apply hu
  simpa only [F,D,neg_zero,hZero₁,hZero₂,stieltjesSpectralPoint_re,mul_self_eq_zero,sub_eq_zero] using hF0

end

end AggarwalHuang
