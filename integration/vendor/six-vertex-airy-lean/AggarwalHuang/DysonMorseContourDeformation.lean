import AggarwalHuang.DysonContourLocalModification
import AggarwalHuang.DysonMorsePatchedArcs

/-!
# Exact native contour deformations outside the local Dyson pole disk
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory Metric
open scoped Topology

noncomputable section

theorem dysonGlobalMorsePatch_eq_of_outside {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (c : ℂ) (p : ℝ → ℂ → ℂ)
    {w : ℂ} (hw : v/4000 < ‖w-((u:ℂ)+(v:ℂ)*I)‖) :
    dysonGlobalMorsePatch x t u v G c p w=w := by
  classical
  dsimp only [dysonGlobalMorsePatch]
  apply Set.piecewise_eq_of_notMem
  intro h
  exact hw.not_ge (Metric.mem_closedBall.mp h)

/-- The native local patch changes no integral whose integrand has a primitive
on the saddle disk, provided its two endpoint values lie outside the support. -/
theorem DysonContourArc.integral_eq_dysonMorse_patch {a b : ℝ} (hab : a ≤ b)
    (γ δ : DysonContourArc a b) {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    (hPath : δ.path=dysonGlobalMorsePatch x t u v G c p ∘ γ.path)
    (hA : v/4000 < ‖γ.path a-((u:ℂ)+(v:ℂ)*I)‖)
    (hB : v/4000 < ‖γ.path b-((u:ℂ)+(v:ℂ)*I)‖)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)))
    (hfγ : ContinuousOn f (γ.path '' Icc a b))
    (hfδ : ContinuousOn f (δ.path '' Icc a b)) : δ.integral f=γ.integral f := by
  let s := (u:ℂ)+(v:ℂ)*I
  let K := Metric.closedBall s (v/4000)
  have hOutside (q : ℝ) (hq : γ.path q ∉ K) : δ.path q=γ.path q := by
    rw [hPath,Function.comp_apply]
    exact dysonGlobalMorsePatch_eq_of_outside x t u v G c p (lt_of_not_ge hq)
  apply γ.integral_eq_of_local_holomorphic hab δ (K := K) Metric.isClosed_closedBall s (v/400)
    hOutside ?_ ?_ ?_ hf hfγ hfδ
  · intro q _ hq
    have hγ : γ.path q ∈ Metric.ball s (v/400) := by
      apply Metric.mem_ball.mpr
      have h := Metric.mem_closedBall.mp hq
      linarith only [h,hv]
    refine ⟨hγ,?_⟩
    rw [hPath,Function.comp_apply]
    rcases dysonGlobalMorsePatch_eq_or_image_near_saddle x ht hv hMass G hG hSrc hTarget c hc p hNorm
      (γ.path q) with hFix | hImg
    · rwa [hFix]
    · exact Metric.mem_ball.mpr hImg
  · rw [hPath,Function.comp_apply]
    exact dysonGlobalMorsePatch_eq_of_outside x t u v G c p hA
  · rw [hPath,Function.comp_apply]
    exact dysonGlobalMorsePatch_eq_of_outside x t u v G c p hB

theorem dysonGlobalMorsePatch_ne_of_pole_outside {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    {w z : ℂ} (hz : v/400 ≤ ‖z-((u:ℂ)+(v:ℂ)*I)‖) (hw : w ≠ z) :
    dysonGlobalMorsePatch x t u v G c p w ≠ z := by
  rcases dysonGlobalMorsePatch_eq_or_image_near_saddle x ht hv hMass G hG hSrc hTarget c hc p hNorm w with hFix | hImg
  · rwa [hFix]
  · intro he
    rw [he] at hImg
    exact hz.not_gt hImg

/-- Entire numerators with any finite-order pole outside the saddle disk are
preserved exactly by the actual native Morse contour deformation. -/
theorem DysonContourArc.integral_entire_pole_eq_dysonMorse_patch {a b : ℝ} (hab : a ≤ b)
    (γ δ : DysonContourArc a b) {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    (hPath : δ.path=dysonGlobalMorsePatch x t u v G c p ∘ γ.path)
    (hA : v/4000 < ‖γ.path a-((u:ℂ)+(v:ℂ)*I)‖)
    (hB : v/4000 < ‖γ.path b-((u:ℂ)+(v:ℂ)*I)‖)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) (k : ℕ)
    (hz : v/400 ≤ ‖z-((u:ℂ)+(v:ℂ)*I)‖)
    (hAvoid : ∀ q ∈ Icc a b,γ.path q ≠ z) :
    δ.integral (fun w => F w/(w-z)^k)=γ.integral (fun w => F w/(w-z)^k) := by
  have hLocal (w : ℂ) (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) : w ≠ z := by
    intro he
    rw [he] at hw
    exact hz.not_gt (Metric.mem_ball.mp hw)
  have hδAvoid (q : ℝ) (hq : q ∈ Icc a b) : δ.path q ≠ z := by
    rw [hPath,Function.comp_apply]
    exact dysonGlobalMorsePatch_ne_of_pole_outside x ht hv hMass G hG hSrc hTarget c hc p hNorm hz (hAvoid q hq)
  apply γ.integral_eq_dysonMorse_patch hab δ x ht hv hMass G hG hSrc hTarget c hc p hNorm hPath hA hB
  · intro w hw
    exact (hF w).differentiableWithinAt.div
      (((differentiableWithinAt_id).sub_const z).pow k) (pow_ne_zero _ (sub_ne_zero.mpr (hLocal w hw)))
  · apply hF.continuous.continuousOn.div ((continuousOn_id.sub continuousOn_const).pow k)
    rintro w ⟨q,hq,rfl⟩
    exact pow_ne_zero _ (sub_ne_zero.mpr (hAvoid q hq))
  · apply hF.continuous.continuousOn.div ((continuousOn_id.sub continuousOn_const).pow k)
    rintro w ⟨q,hq,rfl⟩
    exact pow_ne_zero _ (sub_ne_zero.mpr (hδAvoid q hq))

/-- The deformed descent arc and its exact integral-preservation property are
constructed together, for every entire numerator and every exterior pole. -/
theorem exists_dysonMorse_descent_arc_preserving_exterior_poles {a b : ℝ}
    (hab : a ≤ b) (γ : DysonContourArc a b) {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (c : ℂ) (hc : ‖c‖=1)
    (hA : v/4000 < ‖γ.path a-((u:ℂ)+(v:ℂ)*I)‖)
    (hB : v/4000 < ‖γ.path b-((u:ℂ)+(v:ℂ)*I)‖) :
    ∃ δ : DysonContourArc a b,
      δ.path=dysonGlobalMorsePatch x t u v G c quadraticDescentCompression ∘ γ.path ∧
      (∀ q,‖δ.velocity q‖ ≤ 16*‖γ.velocity q‖) ∧
      ∀ (F : ℂ → ℂ),Differentiable ℂ F → ∀ (z : ℂ) (k : ℕ),
        v/400 ≤ ‖z-((u:ℂ)+(v:ℂ)*I)‖ →
        (∀ q ∈ Icc a b,γ.path q ≠ z) →
        δ.integral (fun w => F w/(w-z)^k)=γ.integral (fun w => F w/(w-z)^k) := by
  obtain ⟨δ,hPath,hVel⟩ := exists_dysonGlobalMorse_descent_arc hab γ x ht hv hMass G hG hSrc hTarget c hc
  refine ⟨δ,hPath,hVel,?_⟩
  intro F hF z k hz hAvoid
  exact γ.integral_entire_pole_eq_dysonMorse_patch hab δ x ht hv hMass G hG hSrc hTarget c hc
    quadraticDescentCompression (fun θ hθ w => quadraticDescentCompression_norm_le hθ w)
    hPath hA hB hF z k hz hAvoid

theorem exists_dysonMorse_ascent_arc_preserving_exterior_poles {a b : ℝ}
    (hab : a ≤ b) (γ : DysonContourArc a b) {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (c : ℂ) (hc : ‖c‖=1)
    (hA : v/4000 < ‖γ.path a-((u:ℂ)+(v:ℂ)*I)‖)
    (hB : v/4000 < ‖γ.path b-((u:ℂ)+(v:ℂ)*I)‖) :
    ∃ δ : DysonContourArc a b,
      δ.path=dysonGlobalMorsePatch x t u v G c quadraticAscentCompression ∘ γ.path ∧
      (∀ q,‖δ.velocity q‖ ≤ 16*‖γ.velocity q‖) ∧
      ∀ (F : ℂ → ℂ),Differentiable ℂ F → ∀ (z : ℂ) (k : ℕ),
        v/400 ≤ ‖z-((u:ℂ)+(v:ℂ)*I)‖ →
        (∀ q ∈ Icc a b,γ.path q ≠ z) →
        δ.integral (fun w => F w/(w-z)^k)=γ.integral (fun w => F w/(w-z)^k) := by
  obtain ⟨δ,hPath,hVel⟩ := exists_dysonGlobalMorse_ascent_arc hab γ x ht hv hMass G hG hSrc hTarget c hc
  refine ⟨δ,hPath,hVel,?_⟩
  intro F hF z k hz hAvoid
  exact γ.integral_entire_pole_eq_dysonMorse_patch hab δ x ht hv hMass G hG hSrc hTarget c hc
    quadraticAscentCompression (fun θ hθ w => quadraticAscentCompression_norm_le hθ w)
    hPath hA hB hF z k hz hAvoid

end
end AggarwalHuang
