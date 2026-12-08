import AggarwalHuang.DysonMorseForwardProjection
import AggarwalHuang.DysonGlobalMorseHomotopy

/-!
# Constructed ascent parameters for the actual characteristic-boundary core
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

def dysonMorseBoundaryCoreParameter {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (u v : ℝ) (c : ℂ) (r : ℝ) : ℝ :=
  (dysonSaddleMorseCoordinate x t u v
    (stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) r)/c).re

def dysonMorseBoundaryCoreParameterDeriv {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (u v : ℝ) (c : ℂ) (r : ℝ) : ℝ :=
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let hμ := dysonEmpiricalLaw_ne_zero x
  let hτ := mul_pos ht (criticalCount_pos m)
  (stieltjesBoundaryObservationVelocity μ hμ hτ r*
    deriv (dysonSaddleMorseCoordinate x t u v) (stieltjesBoundaryObservationPath μ hμ hτ r)/c).re

theorem dysonMorse_boundary_core_parameter_properties {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {a b : ℝ}
    (hCore : ∀ r ∈ Icc a b,
      ‖stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
        (mul_pos ht (criticalCount_pos m)) r-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/8000) :
    let σ := dysonMorseBoundaryCoreParameter x ht u v c
    let σ' := dysonMorseBoundaryCoreParameterDeriv x ht u v c
    ContinuousOn σ (Icc a b) ∧ ContinuousOn σ' (Icc a b) ∧
      (∀ r ∈ Icc a b,HasDerivAt σ (σ' r) r) ∧
      MapsTo σ (Icc a b) (Icc (-v/1600) (v/1600)) ∧ StrictMonoOn σ (Icc a b) ∧
      (∀ r ∈ Icc a b,
        dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
          (stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
            (mul_pos ht (criticalCount_pos m)) r)=G.symm ((σ r:ℂ)*c)) ∧
      ∀ r ∈ Icc a b,(σ r:ℂ)*c ∈ G.target := by
  intro σ σ'
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let hμ := dysonEmpiricalLaw_ne_zero x
  let hτ := mul_pos ht (criticalCount_pos m)
  let W := stieltjesBoundaryObservationPath μ hμ hτ
  let C := dysonSaddleMorseCoordinate x t u v
  let s := (u:ℂ)+(v:ℂ)*I
  have hMem (r : ℝ) (hr : r ∈ Icc a b) : W r ∈ Metric.ball s (v/400) := by
    rw [Metric.mem_ball,dist_eq_norm]
    have h := hCore r hr
    change ‖W r-s‖ ≤ v/8000 at h
    linarith only [h,hv]
  have hMem' (r : ℝ) (hr : r ∈ Icc a b) : W r ∈ Metric.ball s (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm]
    have h := hCore r hr
    change ‖W r-s‖ ≤ v/8000 at h
    linarith only [h,hv]
  have hPos (r : ℝ) (hr : r ∈ Icc a b) : 0 < (W r).im := by
    have hDist : ‖W r-s‖ < v/400 := Metric.mem_ball.mp (hMem r hr)
    have h := Complex.abs_im_le_norm (W r-s)
    rw [Complex.sub_im,show s.im=v by simp [s]] at h
    linarith only [(abs_le.mp h).1,hDist,hv]
  have hD (r : ℝ) (hr : r ∈ Icc a b) : HasDerivAt σ (σ' r) r :=
    (hasDerivAt_dysonMorse_boundary_projection x ht hv hMass c hc hcRe hAsc r (hMem r hr)).1
  have hσ : ContinuousOn σ (Icc a b) := fun r hr => (hD r hr).continuousAt.continuousWithinAt
  have hDvel : ContinuousOn (stieltjesBoundaryObservationVelocity μ hμ hτ) (Icc a b) :=
    fun r hr => (continuousAt_stieltjesBoundaryObservationVelocity μ hμ hτ (hPos r hr)).continuousWithinAt
  have hCderiv : ContinuousOn (deriv C) (Metric.ball s (v/100)) :=
    (((dysonSaddleMorseCoordinate_properties x ht hv hMass).1).deriv Metric.isOpen_ball).continuousOn
  have hW : ContinuousOn W (Icc a b) := (continuous_stieltjesBoundaryObservationPath μ hμ hτ).continuousOn
  have hσ' : ContinuousOn σ' (Icc a b) :=
    Complex.continuous_re.comp_continuousOn ((hDvel.mul (hCderiv.comp hW hMem')).div_const c)
  have hMaps : MapsTo σ (Icc a b) (Icc (-v/1600) (v/1600)) := by
    intro r hr
    have hCore' : ‖W r-s‖ ≤ v/2000 := by
      have h := hCore r hr
      change ‖W r-s‖ ≤ v/8000 at h
      linarith only [h,hv]
    have hBound := (dysonMorseCoordinate_enlarged_core_bounds x ht hv hMass G hG hSrc hCore').2.1
    have h := Complex.abs_re_le_norm (C (W r)/c)
    rw [norm_div,hc,div_one] at h
    have hAbs : |σ r| ≤ v/1600 := h.trans hBound
    exact ⟨by simpa only [neg_div] using (abs_le.mp hAbs).1,(abs_le.mp hAbs).2⟩
  have hMono : StrictMonoOn σ (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hσ
    intro r hr
    rw [(hD r (interior_subset hr)).deriv]
    have hLower := (hasDerivAt_dysonMorse_boundary_projection x ht hv hMass c hc hcRe hAsc r
      (hMem r (interior_subset hr))).2
    have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
      (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
    change (1/6:ℝ) ≤ t*‖dysonSaddleHessian x u v‖*σ' r at hLower
    by_contra! hBad
    have h := mul_nonpos_of_nonneg_of_nonpos (mul_pos ht hH).le hBad
    linarith only [hLower,h]
  refine ⟨hσ,hσ',hD,hMaps,hMono,?_,?_⟩
  · intro r hr
    rw [dysonGlobalMorsePatch_eq_axis_on_core x hv G c quadraticAscentCompression (hCore r hr),
      quadraticAscentCompression_zero]
    congr 1
    change c*((σ r:ℝ):ℂ)=(σ r:ℂ)*c
    ring
  · intro r hr
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hc,mul_one]
    exact abs_le.mpr ⟨by simpa only [neg_div] using (hMaps hr).1,(hMaps hr).2⟩

theorem exists_dysonMorse_boundary_core_interval {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) :
    let E := dysonGraphEdge t x u v
    ∃ a b : ℝ,a < E ∧ E < b ∧ ∀ r ∈ Icc a b,
      ‖stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
        (mul_pos ht (criticalCount_pos m)) r-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/8000 := by
  intro E
  let W := stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))
  let s := (u:ℂ)+(v:ℂ)*I
  have hAt : W E=s := stieltjesSubordination_at_dysonSaddle x ht hv hMass
  have hCont : Continuous (fun r : ℝ => ‖W r-s‖) :=
    ((continuous_stieltjesBoundaryObservationPath _ _ _).sub continuous_const).norm
  have hEvent : ∀ᶠ r in 𝓝 E,‖W r-s‖ < v/8000 :=
    hCont.continuousAt.eventually (Iio_mem_nhds (by
      change ‖W E-s‖ < v/8000
      rw [hAt,sub_self,norm_zero]
      positivity))
  obtain ⟨ε,hε,hBall⟩ := Metric.eventually_nhds_iff.mp hEvent
  refine ⟨E-ε/2,E+ε/2,by linarith only [hε],by linarith only [hε],?_⟩
  intro r hr
  apply (hBall ?_).le
  rw [dist_eq_norm,Real.norm_eq_abs]
  exact abs_lt.mpr ⟨by linarith only [hr.1,hε],by linarith only [hr.2,hε]⟩

end
end AggarwalHuang
