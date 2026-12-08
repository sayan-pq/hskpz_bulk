import AggarwalHuang.DysonMorseContourRegularity
import AggarwalHuang.CompactKernelBound

/-!
# The actual patched count kernel on compact contour rectangles
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def dysonMorsePatchedRawCountKernel {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (u v : ℝ) (G : OpenPartialHomeomorph ℂ ℂ) (c : ℂ) (p : ℝ × ℝ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  let W := dysonGlobalMorsePatch x t u v G c quadraticDescentCompression (stieltjesSpectralPoint u p.1)
  let Z := dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
    (stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) p.2)
  (F Z)⁻¹*deriv F W/(W-Z)

theorem continuousOn_dysonMorsePatchedRawCountKernel_off_saddle {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ)) :
    ContinuousOn (dysonMorsePatchedRawCountKernel x ht u v G c)
      ({p : ℝ × ℝ | 0 < p.1} \ {(v,dysonGraphEdge t x u v)}) := by
  let E := dysonGraphEdge t x u v
  let S := {p : ℝ × ℝ | 0 < p.1} \ {(v,E)}
  let D := dysonGlobalMorsePatch x t u v G c quadraticDescentCompression
  let A := dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
  let B := stieltjesBoundaryObservationPath (dysonEmpiricalLaw x : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m))
  let W := fun p : ℝ × ℝ => D (stieltjesSpectralPoint u p.1)
  let Z := fun p : ℝ × ℝ => A (B p.2)
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hZero : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hD : Continuous D := by
    simpa only [dysonGlobalMorseHomotopy_zero] using
      (dysonGlobalMorseHomotopy_descent_properties x ht hv hMass G hG hSrc hTarget c hc hAsc hZero).1
  have hA : Continuous A := by
    simpa only [dysonGlobalMorseHomotopy_zero] using
      (dysonGlobalMorseHomotopy_ascent_properties x ht hv hMass G hG hSrc hTarget c hc hAsc hZero).1
  have hW : Continuous W := hD.comp (by dsimp only [stieltjesSpectralPoint]; fun_prop)
  have hZ : Continuous Z := hA.comp ((continuous_stieltjesBoundaryObservationPath _ _ _).comp continuous_snd)
  have hFZ (p : ℝ × ℝ) (hp : p ∈ S) : F (Z p) ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i
    exact dysonGlobalMorsePatch_ne_source x ht hv hMass G hG hSrc hTarget c hc quadraticAscentCompression
      (fun θ hθ z => quadraticAscentCompression_norm_le hθ z)
      (stieltjesSubordination_dysonEmpirical_ne_source x ht p.2) i
  have hPole (p : ℝ × ℝ) (hp : p ∈ S) : W p ≠ Z p := by
    have hne : (p.1,p.2) ≠ (v,E) := by
      intro he
      exact hp.2 (mem_singleton_iff.mpr he)
    simpa only [dysonGlobalMorseHomotopy_zero] using
      dysonGlobalMorseHomotopy_actual_contours_ne_of_pair_ne x ht hv hMass G hG hSrc hTarget c hc hAsc
        hZero hZero hp.1 hne
  have h := continuousOn_weighted_entire_countKernel hW.continuousOn hZ.continuousOn
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (1:ℂ)) S)
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (1:ℂ)) S)
    (differentiable_gaussianInverseHeatIntegrand _ _ _) hFZ hPole
  simpa only [one_mul] using h

theorem norm_dysonMorsePatchedRawCountKernel_core_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)).im=
      Real.pi*((k:ℝ)+1/2))
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {p : ℝ × ℝ}
    (hp : p ∈ (Icc (v-v/16000) (v+v/16000)) ×ˢ
      (Icc (dysonGraphEdge t x u v-Real.sqrt t/(128000*(m+1:ℝ)))
        (dysonGraphEdge t x u v+Real.sqrt t/(128000*(m+1:ℝ))))) :
    ‖dysonMorsePatchedRawCountKernel x ht u v G c p‖ ≤ 16*‖dysonSaddleHessian x u v‖ := by
  have hb : ‖I*c‖=1 := by rw [norm_mul,norm_I,hc,one_mul]
  have hDes : dysonSaddleHessian x u v*(I*c)^2=-(‖dysonSaddleHessian x u v‖:ℂ) := by
    calc
      _ = -(dysonSaddleHessian x u v*c^2) := by rw [mul_pow,I_sq]; ring
      _ = _ := by rw [hAsc]
  obtain ⟨-,-,-,hMapρ,-,hρPath,-⟩ :=
    dysonMorse_vertical_core_parameter_properties x ht hv hMass G hG hSrc hTarget c hc hcRe
  obtain ⟨-,-,-,hMapσ,-,hσPath,-⟩ :=
    dysonMorse_boundary_core_parameter_properties x ht hv hMass G hG hSrc hTarget c hc hcRe hAsc
      (dysonMorse_boundary_halfPhase_core_interval x ht hv hMass k hPhase)
  have hRaw := norm_dysonMorse_actual_raw_count_kernel_le x ht hv hMass G hG hSrc hTarget
    (I*c) c hb hc rfl hDes hAsc
    (p := (dysonMorseVerticalCoreParameter x t u v c p.1,dysonMorseBoundaryCoreParameter x ht u v c p.2))
    ⟨hMapρ hp.1,hMapσ hp.2⟩
  unfold dysonMorsePatchedRawCountKernel
  rw [hρPath p.1 hp.1,hσPath p.2 hp.2]
  exact hRaw

theorem exists_bound_dysonMorsePatchedRawCountKernel_compact {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hPhase : (finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)).im=
      Real.pi*((k:ℝ)+1/2))
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {qa qb ra rb : ℝ} (hqa : 0 < qa) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ p ∈ (Icc qa qb) ×ˢ (Icc ra rb),
      ‖dysonMorsePatchedRawCountKernel x ht u v G c p‖ ≤ C := by
  let E := dysonGraphEdge t x u v
  let D := Real.sqrt t/(128000*(m+1:ℝ))
  let S := (Icc qa qb) ×ˢ (Icc ra rb)
  let U := (Ioo (v-v/16000) (v+v/16000)) ×ˢ (Ioo (E-D) (E+D))
  have hD : 0 < D := by dsimp only [D]; positivity
  have hPoint : (v,E) ∈ U := by
    constructor
    · constructor <;> linarith only [hv]
    · constructor <;> linarith only [hD]
  have hCont : ContinuousOn (dysonMorsePatchedRawCountKernel x ht u v G c) (S \ {(v,E)}) :=
    (continuousOn_dysonMorsePatchedRawCountKernel_off_saddle x ht hv hMass G hG hSrc hTarget c hc hAsc).mono
      (fun p hp => ⟨hqa.trans_le hp.1.1.1,hp.2⟩)
  apply IsCompact.exists_norm_bound_of_continuousOn_except_point
    (isCompact_Icc.prod isCompact_Icc) (isOpen_Ioo.prod isOpen_Ioo) hPoint hCont
  intro p hp
  exact norm_dysonMorsePatchedRawCountKernel_core_le x ht hv hMass k hPhase G hG hSrc hTarget c hc hcRe hAsc
    ⟨⟨hp.2.1.1.le,hp.2.1.2.le⟩,⟨hp.2.2.1.le,hp.2.2.2.le⟩⟩

end
end AggarwalHuang
