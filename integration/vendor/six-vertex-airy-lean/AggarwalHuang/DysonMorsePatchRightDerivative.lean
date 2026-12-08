import AggarwalHuang.DysonGlobalMorsePatchLipschitz
import AggarwalHuang.DysonGlobalMorseHomotopy
import AggarwalHuang.RightDerivativeMinMax
import AggarwalHuang.RightDerivativeLipschitz

/-! # Right derivatives of the actual Morse patch cutoffs and compressions -/

namespace AggarwalHuang

open Complex Set Filter Metric
open scoped Topology NNReal

noncomputable section

set_option maxHeartbeats 1500000

theorem exists_hasDerivWithinAt_dysonMorsePatchCutoff_right
    (s : ℂ) {v : ℝ} (hv : 0 < v) {γ : ℝ → ℂ} {d : ℂ} {q : ℝ}
    (hγ : HasDerivWithinAt γ d (Ioi q) q) :
    ∃ e : ℝ,HasDerivWithinAt (fun r => dysonMorsePatchCutoff s v (γ r)) e (Ioi q) q ∧
      |e| ≤ (8000/v)*‖d‖ := by
  obtain ⟨a,ha,haBound⟩ := exists_hasDerivWithinAt_norm_right (hγ.sub_const s)
  have hAffine := ((ha.const_mul 8000).div_const v).sub_const 1
  obtain ⟨b,hb,hbBound⟩ := exists_hasDerivWithinAt_max_right_abs_le
    (hasDerivWithinAt_const q (Ioi q) (0:ℝ)) hAffine
    (show |(0:ℝ)| ≤ (8000/v)*‖d‖ by rw [abs_zero]; positivity) (by
      rw [abs_div,abs_mul,abs_of_pos hv,abs_of_pos (by norm_num : (0:ℝ) < 8000)]
      simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left haBound (by norm_num : (0:ℝ) ≤ 8000)) hv.le)
  obtain ⟨e,he,heBound⟩ := exists_hasDerivWithinAt_min_right_abs_le
    (hasDerivWithinAt_const q (Ioi q) (1:ℝ)) hb
    (show |(0:ℝ)| ≤ (8000/v)*‖d‖ by rw [abs_zero]; positivity) hbBound
  exact ⟨e,he,heBound⟩

theorem exists_hasDerivWithinAt_quadraticDescentCompression_right
    {θ : ℝ → ℝ} {z : ℝ → ℂ} {a q : ℝ} {b : ℂ}
    (hθ : HasDerivWithinAt θ a (Ioi q) q) (hz : HasDerivWithinAt z b (Ioi q) q) :
    ∃ e : ℂ,HasDerivWithinAt (fun r => quadraticDescentCompression (θ r) (z r)) e (Ioi q) q := by
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt q hz
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt q hz
  have hReal := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt q (hθ.mul hRe)
  have hImag := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt q hIm
  have h := hReal.add (hImag.mul_const I)
  refine ⟨((a*(z q).re+θ q*b.re:ℝ):ℂ)+(b.im:ℂ)*I,?_⟩
  convert h using 1
  funext r
  apply Complex.ext <;> simp [quadraticDescentCompression]

theorem exists_hasDerivWithinAt_quadraticAscentCompression_right
    {θ : ℝ → ℝ} {z : ℝ → ℂ} {a q : ℝ} {b : ℂ}
    (hθ : HasDerivWithinAt θ a (Ioi q) q) (hz : HasDerivWithinAt z b (Ioi q) q) :
    ∃ e : ℂ,HasDerivWithinAt (fun r => quadraticAscentCompression (θ r) (z r)) e (Ioi q) q := by
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt q hz
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt q hz
  have hReal := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt q hRe
  have hImag := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt q (hθ.mul hIm)
  have h := hReal.add (hImag.mul_const I)
  refine ⟨(b.re:ℂ)+((a*(z q).im+θ q*b.im:ℝ):ℂ)*I,?_⟩
  convert h using 1
  funext r
  apply Complex.ext <;> simp [quadraticAscentCompression]

theorem dysonGlobalMorsePatch_eq_self_of_outside {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (c : ℂ) (p : ℝ → ℂ → ℂ) {w : ℂ}
    (hw : v/4000 < ‖w-((u:ℂ)+(v:ℂ)*I)‖) : dysonGlobalMorsePatch x t u v G c p w=w := by
  classical
  have hNot : w ∉ Metric.closedBall ((u:ℂ)+(v:ℂ)*I) (v/4000) := by
    simpa only [Metric.mem_closedBall,dist_eq_norm,not_le] using hw
  simp only [dysonGlobalMorsePatch,Set.piecewise_eq_of_notMem _ _ _ hNot,id_eq]

theorem exists_hasDerivWithinAt_dysonGlobalMorsePatch_right
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (c : ℂ) (hc : ‖c‖=1)
    (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    (hOne : ∀ z : ℂ,p 1 z=z)
    (hRight : ∀ {θ : ℝ → ℝ} {z : ℝ → ℂ} {a q : ℝ} {b : ℂ},
      HasDerivWithinAt θ a (Ioi q) q → HasDerivWithinAt z b (Ioi q) q →
        ∃ e : ℂ,HasDerivWithinAt (fun r => p (θ r) (z r)) e (Ioi q) q)
    {γ : ℝ → ℂ} {d : ℂ} {q : ℝ} (hγ : HasDerivWithinAt γ d (Ioi q) q) :
    ∃ e : ℂ,HasDerivWithinAt (dysonGlobalMorsePatch x t u v G c p ∘ γ) e (Ioi q) q := by
  let s := (u:ℂ)+(v:ℂ)*I
  let C := dysonSaddleMorseCoordinate x t u v
  by_cases hIn : γ q ∈ Metric.ball s (v/2000)
  · have hq : ‖γ q-s‖ ≤ v/2000 := (by simpa only [Metric.mem_ball,dist_eq_norm] using hIn :
        ‖γ q-s‖ < v/2000).le
    have hSmall : γ q ∈ Metric.ball s (v/100) := by
      rw [Metric.mem_ball,dist_eq_norm]
      linarith only [hq,hv]
    have hCDiff := (dysonSaddleMorseCoordinate_properties x ht hv hMass).1
    have hC := (hCDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hSmall)).hasDerivAt
    obtain ⟨a,hθ,_⟩ := exists_hasDerivWithinAt_dysonMorsePatchCutoff_right s hv hγ
    have hZ := (hC.scomp_hasDerivWithinAt q hγ).div_const c
    obtain ⟨b,hP⟩ := hRight hθ hZ
    have hζ := hP.const_mul c
    have hArg := dysonGlobalMorsePatch_chartArgument_mem x ht hv hMass G hG hSrc hTarget c hc p hNorm hq
    have hInverse := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hArg).1
    have hChart := hInverse.scomp_hasDerivWithinAt q hζ
    have hNear : ∀ᶠ r in 𝓝[Ioi q] q,‖γ r-s‖ ≤ v/2000 := by
      have h := hγ.continuousWithinAt.eventually (Metric.isOpen_ball.mem_nhds hIn)
      exact h.mono fun r hr => (by simpa only [Metric.mem_ball,dist_eq_norm] using hr : ‖γ r-s‖ < v/2000).le
    refine ⟨_,hChart.congr_of_eventuallyEq ?_ ?_⟩
    · exact hNear.mono fun r hr => dysonGlobalMorsePatch_eq_chart_on_enlarged_core
        x ht hv hMass G hG hSrc c hc p hOne hr
    · exact dysonGlobalMorsePatch_eq_chart_on_enlarged_core x ht hv hMass G hG hSrc c hc p hOne hq
  · have hFar : v/2000 ≤ ‖γ q-s‖ := by
      simpa only [Metric.mem_ball,dist_eq_norm,not_lt] using hIn
    have hOut : v/4000 < ‖γ q-s‖ := by linarith only [hFar,hv]
    have hOpen : IsOpen {w : ℂ | v/4000 < ‖w-s‖} :=
      isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)
    have hNear : ∀ᶠ r in 𝓝[Ioi q] q,v/4000 < ‖γ r-s‖ :=
      hγ.continuousWithinAt.eventually (hOpen.mem_nhds hOut)
    refine ⟨d,hγ.congr_of_eventuallyEq ?_ ?_⟩
    · exact hNear.mono fun _ hr => dysonGlobalMorsePatch_eq_self_of_outside x t u v G c p hr
    · exact dysonGlobalMorsePatch_eq_self_of_outside x t u v G c p hOut

theorem exists_hasDerivWithinAt_dysonGlobalMorse_descent_right
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (c : ℂ) (hc : ‖c‖=1)
    {γ : ℝ → ℂ} {d : ℂ} {q : ℝ} (hγ : HasDerivWithinAt γ d (Ioi q) q) :
    ∃ e : ℂ,HasDerivWithinAt (dysonGlobalMorsePatch x t u v G c quadraticDescentCompression ∘ γ)
      e (Ioi q) q ∧ ‖e‖ ≤ 16*‖d‖ := by
  obtain ⟨e,he⟩ := exists_hasDerivWithinAt_dysonGlobalMorsePatch_right x ht hv hMass G hG hSrc hTarget c hc
    quadraticDescentCompression (fun _ hθ z => quadraticDescentCompression_norm_le hθ z)
    quadraticDescentCompression_one (fun hθ hz => exists_hasDerivWithinAt_quadraticDescentCompression_right hθ hz) hγ
  refine ⟨e,he,?_⟩
  simpa only [NNReal.coe_ofNat] using norm_right_derivative_comp_le
    (lipschitzWith_dysonGlobalMorse_descent x ht hv hMass G hG hSrc hTarget c hc) hγ he

theorem exists_hasDerivWithinAt_dysonGlobalMorse_ascent_right
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (c : ℂ) (hc : ‖c‖=1)
    {γ : ℝ → ℂ} {d : ℂ} {q : ℝ} (hγ : HasDerivWithinAt γ d (Ioi q) q) :
    ∃ e : ℂ,HasDerivWithinAt (dysonGlobalMorsePatch x t u v G c quadraticAscentCompression ∘ γ)
      e (Ioi q) q ∧ ‖e‖ ≤ 16*‖d‖ := by
  obtain ⟨e,he⟩ := exists_hasDerivWithinAt_dysonGlobalMorsePatch_right x ht hv hMass G hG hSrc hTarget c hc
    quadraticAscentCompression (fun _ hθ z => quadraticAscentCompression_norm_le hθ z)
    quadraticAscentCompression_one (fun hθ hz => exists_hasDerivWithinAt_quadraticAscentCompression_right hθ hz) hγ
  refine ⟨e,he,?_⟩
  simpa only [NNReal.coe_ofNat] using norm_right_derivative_comp_le
    (lipschitzWith_dysonGlobalMorse_ascent x ht hv hMass G hG hSrc hTarget c hc) hγ he

end
end AggarwalHuang
