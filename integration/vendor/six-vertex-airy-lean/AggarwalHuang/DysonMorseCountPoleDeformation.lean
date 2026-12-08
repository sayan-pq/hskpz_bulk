import AggarwalHuang.DysonMorseContourDeformation
import AggarwalHuang.DysonMorseContourRegularity

/-!
# Exact outer-count integral preservation away from the saddle disk

The inverse starting-polynomial factor is holomorphic in the upper saddle
disk. Thus the actual outer count kernel is preserved under the local
ascent deformation whenever the fixed descent point is outside that disk.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem DysonContourArc.integral_countKernel_eq_dysonMorse_ascent
    {a b : ℝ} (hab : a ≤ b) (γ δ : DysonContourArc a b)
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hPath : δ.path=dysonGlobalMorsePatch x t u v G c quadraticAscentCompression ∘ γ.path)
    (hA : v/4000 < ‖γ.path a-((u:ℂ)+(v:ℂ)*I)‖)
    (hB : v/4000 < ‖γ.path b-((u:ℂ)+(v:ℂ)*I)‖)
    (w : ℂ) (hw : v/400 ≤ ‖w-((u:ℂ)+(v:ℂ)*I)‖)
    (hAvoid : ∀ q ∈ Icc a b,γ.path q ≠ w)
    (hNodes : ∀ q ∈ Icc a b,∀ i,γ.path q ≠ (x i:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    δ.integral (fun z => (F z)⁻¹*deriv F w/(w-z))=
      γ.integral (fun z => (F z)⁻¹*deriv F w/(w-z)) := by
  intro F
  let s := (u:ℂ)+(v:ℂ)*I
  have hNorm := fun θ (hθ : θ ∈ Icc (0:ℝ) 1) z => quadraticAscentCompression_norm_le hθ z
  have hF := differentiable_gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  have hLocalNode (z : ℂ) (hz : z ∈ Metric.ball s (v/400)) : F z ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    have hDist : ‖z-s‖ < v/400 := Metric.mem_ball.mp hz
    have hIm := Complex.abs_im_le_norm (z-s)
    rw [Complex.sub_im,show s.im=v by simp [s]] at hIm
    have hPos : 0 < z.im := by linarith only [(abs_le.mp hIm).1,hDist,hv]
    intro i he
    exact hPos.ne' (by rw [he]; simp)
  have hLocalPole (z : ℂ) (hz : z ∈ Metric.ball s (v/400)) : w-z ≠ 0 := by
    intro he
    have hEq : w=z := sub_eq_zero.mp he
    have hDist := Metric.mem_ball.mp hz
    rw [←hEq] at hDist
    exact hw.not_gt hDist
  have hδAvoid (q : ℝ) (hq : q ∈ Icc a b) : δ.path q ≠ w := by
    rw [hPath,Function.comp_apply]
    exact dysonGlobalMorsePatch_ne_of_pole_outside x ht hv hMass G hG hSrc hTarget c hc
      quadraticAscentCompression hNorm hw (hAvoid q hq)
  have hδNodes (q : ℝ) (hq : q ∈ Icc a b) (i : Fin n) : δ.path q ≠ (x i:ℂ) := by
    rw [hPath,Function.comp_apply]
    exact dysonGlobalMorsePatch_ne_source x ht hv hMass G hG hSrc hTarget c hc
      quadraticAscentCompression hNorm (hNodes q hq) i
  apply γ.integral_eq_dysonMorse_patch hab δ x ht hv hMass G hG hSrc hTarget c hc
    quadraticAscentCompression hNorm hPath hA hB
  · intro z hz
    exact (((hF z).differentiableWithinAt.inv (hLocalNode z hz)).mul_const (deriv F w)).div
      (((hasDerivAt_const z w).differentiableAt.differentiableWithinAt).sub differentiableWithinAt_id) (hLocalPole z hz)
  · apply ((hF.continuous.continuousOn.inv₀ ?_).mul continuousOn_const).div
      ((continuousOn_const : ContinuousOn (fun _ : ℂ => w) (γ.path '' Icc a b)).sub continuousOn_id) ?_
    · rintro z ⟨q,hq,rfl⟩
      exact gaussianInverseHeatIntegrand_ne_zero_of_not_start x t _ _ (hNodes q hq)
    · rintro z ⟨q,hq,rfl⟩
      exact sub_ne_zero.mpr (hAvoid q hq).symm
  · apply ((hF.continuous.continuousOn.inv₀ ?_).mul continuousOn_const).div
      ((continuousOn_const : ContinuousOn (fun _ : ℂ => w) (δ.path '' Icc a b)).sub continuousOn_id) ?_
    · rintro z ⟨q,hq,rfl⟩
      exact gaussianInverseHeatIntegrand_ne_zero_of_not_start x t _ _ (hδNodes q hq)
    · rintro z ⟨q,hq,rfl⟩
      exact sub_ne_zero.mpr (hδAvoid q hq).symm

theorem exists_dysonMorse_ascent_arc_preserving_countKernel
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b)
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hA : v/4000 < ‖γ.path a-((u:ℂ)+(v:ℂ)*I)‖)
    (hB : v/4000 < ‖γ.path b-((u:ℂ)+(v:ℂ)*I)‖)
    (hNodes : ∀ q ∈ Icc a b,∀ i,γ.path q ≠ (x i:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ∃ δ : DysonContourArc a b,
      δ.path=dysonGlobalMorsePatch x t u v G c quadraticAscentCompression ∘ γ.path ∧
      (∀ q,‖δ.velocity q‖ ≤ 16*‖γ.velocity q‖) ∧
      ∀ w : ℂ,v/400 ≤ ‖w-((u:ℂ)+(v:ℂ)*I)‖ →
        (∀ q ∈ Icc a b,γ.path q ≠ w) →
        δ.integral (fun z => (F z)⁻¹*deriv F w/(w-z))=
          γ.integral (fun z => (F z)⁻¹*deriv F w/(w-z)) := by
  intro F
  obtain ⟨δ,hPath,hVel⟩ := exists_dysonGlobalMorse_ascent_arc hab γ x ht hv hMass G hG hSrc hTarget c hc
  refine ⟨δ,hPath,hVel,?_⟩
  intro w hw hAvoid
  exact γ.integral_countKernel_eq_dysonMorse_ascent hab δ x ht hv hMass G hG hSrc hTarget c hc
    hPath hA hB w hw hAvoid hNodes

end
end AggarwalHuang
