import AggarwalHuang.DysonGraphCountContourExtension
import AggarwalHuang.DysonGraphCountIntegrandContinuity

/-!
# The exact real upper-core and cap remainder in the count identity
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1700000

theorem dyson_capped_graph_count_remainder_eq_real_caps_core {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v L M a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (γ : VerticalGraph)
    (hBound : ∀ y,|(γ.path y).re| ≤ L) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M) (hEven : ∀ y : ℝ,(γ.path (-y)).re=(γ.path y).re)
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (ha : a ≤ 0) (hb : 0 ≤ b) (hA : (S a).re < -L) (hB : L < (S b).re)
    (hSource : ∀ i,x i ∈ Ioo (S a).re (S b).re)
    (Γ : DysonEnclosingContour (S a).re (S b).re) (hLower : Γ.lower=Γ.upper.conjugate)
    (hCrossL : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (S a).re (S b).re)),
      (γ.path (Γ.lower.path q).im).re ≠ (Γ.lower.path q).re)
    (hCrossU : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (S a).re (S b).re)),
      (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re)
    (hIntegral : ∀ f : ℂ → ℂ,ContinuousOn f
      (verticalLinePoint (S a).re '' Icc 0 (S a).im ∪ S '' Icc a b ∪
        verticalLinePoint (S b).re '' Icc 0 (S b).im) →
      Γ.upper.integral f=((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral f+
        (c1DysonContourArc S hDiff hDeriv a b).integral f-
          ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral f) :
    let H := dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) γ
    Γ.integral H= -((2*(
      ((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral H+
      (c1DysonContourArc S hDiff hDeriv a b).integral H-
      ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral H).re:ℝ):ℂ) := by
  intro H
  let E := dysonGraphEdge t x u v
  let K := verticalLinePoint (S a).re '' Icc 0 (S a).im ∪ S '' Icc a b ∪
    verticalLinePoint (S b).re '' Icc 0 (S b).im
  have hVC (U : ℝ) : Continuous (verticalLinePoint U) := (VerticalGraph.vertical U).continuous_path
  have hK : IsCompact K :=
    ((isCompact_Icc.image_of_continuousOn (hVC (S a).re).continuousOn).union
      (isCompact_Icc.image_of_continuousOn hDiff.continuous.continuousOn)).union
      (isCompact_Icc.image_of_continuousOn (hVC (S b).re).continuousOn)
  obtain ⟨C,hC⟩ := hK.bddAbove_image Complex.continuous_re.continuousOn
  let c := C+1
  have hRe (z : ℂ) (hz : z ∈ K) : z.re < c :=
    (hC (mem_image_of_mem Complex.re hz)).trans_lt (by dsimp only [c];linarith)
  have hF (z : ℂ) (hz : z ∈ K) : gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z ≠ 0 := by
    rcases hz with (⟨y,hy,rfl⟩|⟨r,hr,rfl⟩)|⟨y,hy,rfl⟩
    · apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
      intro i he
      have h := congrArg Complex.re he
      simp only [verticalLinePoint_re,Complex.ofReal_re] at h
      exact (hSource i).1.ne h
    · apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
      intro i he
      exact (hUpper r).ne' (by rw [he];simp only [Complex.ofReal_im])
    · apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
      intro i he
      have h := congrArg Complex.re he
      simp only [verticalLinePoint_re,Complex.ofReal_re] at h
      exact (hSource i).2.ne' h
  have hCut := continuousOn_dysonGraphCutLogDerivative_capped_footprint x ht hv hMass γ hBound hA hB
    hSource hGraphSaddle hGraphPhase S hZero hUpper hPhase a b (S a).im (S b).im
  let T := dysonGraphCountExtension x t E c γ
  have hTCont : ContinuousOn T K := continuousOn_dysonGraphCountExtension x ht E c γ K hRe hF hCut
  have hCapSide (U p : ℝ) (hp : 0 ≤ p)
      (hImage : verticalLinePoint U '' Icc 0 p ⊆ K)
      (hSep : ∀ y : ℝ,(γ.path y).re ≠ U) :
      ((VerticalGraph.vertical U).arc 0 p).integral H=((VerticalGraph.vertical U).arc 0 p).integral T := by
    apply DysonContourArc.graph_count_integral_eq_extension hp _ x ht E c γ hBound hVel hVelocity
    · intro y hy
      exact hRe _ (hImage ⟨y,hy,rfl⟩)
    · exact ae_of_all _ fun y => by simpa only [VerticalGraph.arc,VerticalGraph.vertical,
        verticalLinePoint_im,verticalLinePoint_re] using hSep y
  have hL : ((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral H=
      ((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral T :=
    hCapSide _ _ (hUpper a).le (fun _ hz => Or.inl (Or.inl hz)) (fun y =>
      ne_of_gt (lt_of_lt_of_le hA (abs_le.mp (hBound y)).1))
  have hR : ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral H=
      ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral T :=
    hCapSide _ _ (hUpper b).le (fun _ hz => Or.inr hz) (fun y =>
      ne_of_lt (lt_of_le_of_lt (abs_le.mp (hBound y)).2 hB))
  have hCore : (c1DysonContourArc S hDiff hDeriv a b).integral H=
      (c1DysonContourArc S hDiff hDeriv a b).integral T := by
    apply DysonContourArc.graph_count_integral_eq_extension (ha.trans hb) _ x ht E c γ hBound hVel hVelocity
    · intro r hr
      exact hRe _ (Or.inl (Or.inr ⟨r,hr,rfl⟩))
    · have hNo : ∀ᵐ r : ℝ ∂volume,r ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_of_ae hNo] with r hr
      intro he
      exact hr ((dyson_radial_ascent_graph_re_collision_iff_zero x hv γ hGraphSaddle hGraphPhase
        S hZero hUpper hPhase r).mp he)
  have hTUpper : Γ.upper.integral T=
      ((VerticalGraph.vertical (S a).re).arc 0 (S a).im).integral H+
        (c1DysonContourArc S hDiff hDeriv a b).integral H-
          ((VerticalGraph.vertical (S b).re).arc 0 (S b).im).integral H := by
    rw [hIntegral T hTCont,←hL,←hCore,←hR]
  have hRealRight : (S b).re < c := by
    have h := hRe (verticalLinePoint (S b).re 0) (Or.inr ⟨0,⟨le_rfl,(hUpper b).le⟩,rfl⟩)
    simpa only [verticalLinePoint_re] using h
  have hAB : (S a).re ≤ (S b).re := by
    have hNonneg : 0 ≤ L := (abs_nonneg _).trans (hBound 0)
    linarith only [hA,hB,hNonneg]
  have hTransfer := Γ.graph_count_integral_eq_extension hAB x ht E c hRealRight γ hBound hVel hVelocity hCrossL hCrossU
  have hReal := Γ.graph_count_extension_integral_eq_real_upper hLower x t E c γ hEven
  exact hTransfer.trans (hReal.trans (by rw [hTUpper]))

end

end AggarwalHuang
