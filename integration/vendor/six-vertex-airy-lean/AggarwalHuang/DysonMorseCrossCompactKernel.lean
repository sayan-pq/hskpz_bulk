import AggarwalHuang.DysonMorseNativeCountIntegrability
import AggarwalHuang.StieltjesBoundaryHeightRegularity

/-!
# The actual globally patched cross-conjugate count kernel

The patched vertical contour stays in the upper half-plane, and the
conjugate patched boundary stays in the lower closed half-plane. Their
count kernel is continuous on every positive vertical parameter and has
a finite bound on each compact parameter rectangle. The conclusion
requires no phase quantization condition.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem dysonGlobalMorsePatch_im_nonneg {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    {w : ℂ} (hw : 0 ≤ w.im) : 0 ≤ (dysonGlobalMorsePatch x t u v G c p w).im := by
  rcases hw.eq_or_lt with hZero|hPos
  · have hReal : w=(w.re:ℂ) := Complex.ext rfl hZero.symm
    rw [hReal,dysonGlobalMorsePatch_ofReal x t u hv G c p]
    exact le_refl 0
  · exact (dysonGlobalMorsePatch_im_pos x ht hv hMass G hG hSrc hTarget c hc p hNorm hPos).le

def dysonMorsePatchedCrossRawCountKernel {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (u v : ℝ) (G : OpenPartialHomeomorph ℂ ℂ) (c : ℂ) (p : ℝ × ℝ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let W := dysonGlobalMorsePatch x t u v G c quadraticDescentCompression (stieltjesSpectralPoint u p.1)
  let Z := conj (dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
    (stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) p.2))
  (F Z)⁻¹*deriv F W/(W-Z)

theorem continuousOn_dysonMorsePatchedCrossRawCountKernel {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ)) :
    ContinuousOn (dysonMorsePatchedCrossRawCountKernel x ht u v G c)
      {p : ℝ × ℝ | 0 < p.1} := by
  let E := dysonGraphEdge t x u v
  let S := {p : ℝ × ℝ | 0 < p.1}
  let D := dysonGlobalMorsePatch x t u v G c quadraticDescentCompression
  let A := dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
  let B := stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))
  let W := fun p : ℝ × ℝ => D (stieltjesSpectralPoint u p.1)
  let Z := fun p : ℝ × ℝ => conj (A (B p.2))
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hZero : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hD : Continuous D := by
    simpa only [dysonGlobalMorseHomotopy_zero] using
      (dysonGlobalMorseHomotopy_descent_properties x ht hv hMass G hG hSrc hTarget c hc hAsc hZero).1
  have hA : Continuous A := by
    simpa only [dysonGlobalMorseHomotopy_zero] using
      (dysonGlobalMorseHomotopy_ascent_properties x ht hv hMass G hG hSrc hTarget c hc hAsc hZero).1
  have hW : Continuous W := hD.comp (by dsimp only [stieltjesSpectralPoint]; fun_prop)
  have hZ : Continuous Z := continuous_conj.comp
    (hA.comp ((continuous_stieltjesBoundaryObservationPath _ _ _).comp continuous_snd))
  have hNode (r : ℝ) (i : Fin (m+1)) : A (B r) ≠ (x i:ℂ) :=
    dysonGlobalMorsePatch_ne_source x ht hv hMass G hG hSrc hTarget c hc quadraticAscentCompression
      (fun θ hθ z => quadraticAscentCompression_norm_le hθ z)
      (stieltjesSubordination_dysonEmpirical_ne_source x ht r) i
  have hFZ (p : ℝ × ℝ) (_hp : p ∈ S) : F (Z p) ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    apply hNode p.2 i
    simpa [Z] using congrArg conj he
  have hPole (p : ℝ × ℝ) (hp : p ∈ S) : W p ≠ Z p := by
    have hPos : 0 < (W p).im := dysonGlobalMorsePatch_im_pos x ht hv hMass G hG hSrc hTarget c hc
      quadraticDescentCompression (fun θ hθ z => quadraticDescentCompression_norm_le hθ z)
      (by simpa only [stieltjesSpectralPoint_im] using hp)
    have hNonneg : 0 ≤ (A (B p.2)).im := dysonGlobalMorsePatch_im_nonneg x ht hv hMass G hG hSrc hTarget c hc
      quadraticAscentCompression (fun θ hθ z => quadraticAscentCompression_norm_le hθ z)
      (stieltjesBoundaryObservation_im_nonneg _ _ _ _)
    intro he
    have hIm := congrArg Complex.im he
    change (W p).im= -(A (B p.2)).im at hIm
    linarith only [hPos,hNonneg,hIm]
  have h := continuousOn_weighted_entire_countKernel hW.continuousOn hZ.continuousOn
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (1:ℂ)) S)
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (1:ℂ)) S)
    (differentiable_gaussianInverseHeatIntegrand _ _ _) hFZ hPole
  simpa only [one_mul] using h

theorem exists_bound_dysonMorsePatchedCrossRawCountKernel_compact {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {qa qb ra rb : ℝ} (hqa : 0 < qa) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ p ∈ (Icc qa qb) ×ˢ (Icc ra rb),
      ‖dysonMorsePatchedCrossRawCountKernel x ht u v G c p‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuousOn_dysonMorsePatchedCrossRawCountKernel x ht hv hMass G hG hSrc hTarget c hc hAsc).mono
      (fun p hp => hqa.trans_le hp.1.1))
  exact ⟨max C 0,le_max_right _ _,fun p hp => (hC p hp).trans (le_max_left _ _)⟩

end
end AggarwalHuang
