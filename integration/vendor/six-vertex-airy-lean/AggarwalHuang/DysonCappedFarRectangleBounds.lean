import AggarwalHuang.DysonSourceRealCappedFarArcs
import AggarwalHuang.RealCappedOppositePoleRectangles
import AggarwalHuang.DysonSmallAscentResidueCorners
import AggarwalHuang.NonnegativeGraphStraddlingSlit
import AggarwalHuang.VerticalGraphCutSideSeparation

/-! # Actual capped far-arm pairs have the source logarithmic corner bounds -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

structure DysonRealCappedFarArcPair (S : ℝ → ℂ) (GA GB : VerticalGraph) (r T : ℝ) where
  order : r ≤ T
  leftArc : DysonContourArc (-T-1) (-r)
  rightArc : DysonContourArc r (T+1)
  left_start : leftArc.path (-T-1)=((S (-T)).re:ℂ)
  left_end : leftArc.path (-r)=S (-r)
  right_start : rightArc.path r=S r
  right_end : rightArc.path (T+1)=((S T).re:ℂ)
  left_data : ∀ q ∈ Icc (-T-1) (-r),0 ≤ (leftArc.path q).im ∧
    (leftArc.path q).re < (GA.path (leftArc.path q).im).re ∧
    (leftArc.path q).re < (GB.path (leftArc.path q).im).re
  right_data : ∀ q ∈ Icc r (T+1),0 ≤ (rightArc.path q).im ∧
    (GA.path (rightArc.path q).im).re < (rightArc.path q).re ∧
    (GB.path (rightArc.path q).im).re < (rightArc.path q).re
  left_cap : ∀ q ∈ Icc (-T-1) (-T),leftArc.path q=
    verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)
  left_radial : ∀ q ∈ Icc (-T) (-r),leftArc.path q=S q
  right_radial : ∀ q ∈ Icc r T,rightArc.path q=S q
  right_cap : ∀ q ∈ Icc T (T+1),rightArc.path q=
    verticalLinePoint (S T).re (affineIntervalParameter (S T).im 0 T (T+1) q)

theorem dyson_capped_far_rectangle_source_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P T : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hOrder : dysonGraphEdge t x u₂ v₂ ≤ dysonGraphEdge t x u₁ v₁)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|=(10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (GA GB : VerticalGraph)
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA (dysonResidueRadialCutoff x u₁ v₁ P) T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB (dysonResidueRadialCutoff x u₂ v₂ P) T) :
    let δ := (10000*P^10)⁻¹/t
    |(C₂.leftArc.integral (fun z => C₁.rightArc.integral (fun w => (z-w)⁻¹^2))-
      C₂.leftArc.integral (fun z => C₁.rightArc.conjugate.integral (fun w => (z-w)⁻¹^2))).re| ≤ 19*Real.log P ∧
    |(C₂.rightArc.integral (fun z => C₁.leftArc.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))-
      C₂.rightArc.integral (fun z => C₁.leftArc.conjugate.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))).re| ≤
        1000*Real.log P := by
  intro δ
  let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
  let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change ‖dysonSaddleHessian x u₁ v₁‖*r₁^2/2=(P^2)⁻¹ at hScale₁
  change ‖dysonSaddleHessian x u₂ v₂‖*r₂^2/2=(P^2)⁻¹ at hScale₂
  have hL₁ : -T-1 ≤ -r₁ := by linarith only [C₁.order]
  have hL₂ : -T-1 ≤ -r₂ := by linarith only [C₂.order]
  have hR₁ : r₁ ≤ T+1 := by linarith only [C₁.order]
  have hR₂ : r₂ ≤ T+1 := by linarith only [C₂.order]
  have hδ : 0 < δ := by dsimp only [δ];positivity
  have hPlain := C₂.leftArc.re_reflected_plain_doublePole_real_caps_eq_finite_corner hL₂ hR₁ C₁.rightArc
    (by rw [C₂.left_start];exact Complex.ofReal_im _)
    (by rw [C₁.right_end];exact Complex.ofReal_im _)
    (by
      intro r hr s hs
      have h := sub_mem_slitPlane_of_graph_strict_right_weak_left GA
        (C₁.right_data s hs).2.2 (C₂.left_data r hr).2.1.le
      simpa only [neg_sub] using h)
    (by
      intro r hr s hs
      have h := conj_sub_mem_slitPlane_of_nonnegative_graph_straddling GA
        (C₁.right_data s hs).1 (C₂.left_data r hr).1
        (C₁.right_data s hs).2.2 (C₂.left_data r hr).2.1.le
      simpa only [neg_sub] using h)
  have hExp := C₂.rightArc.re_reflected_exponential_doublePole_real_caps_eq_finite_corner hR₂ hL₁ C₁.leftArc hδ
    (by rw [C₂.right_end];exact Complex.ofReal_im _)
    (by rw [C₁.left_start];exact Complex.ofReal_im _)
    (fun r hr s hs => sub_mem_slitPlane_of_graph_strict_right_weak_left GA
      (C₂.right_data r hr).2.1 (C₁.left_data s hs).2.2.le)
    (fun r hr s hs => sub_conj_mem_slitPlane_of_nonnegative_graph_straddling GA
      (C₂.right_data r hr).1 (C₁.left_data s hs).1
      (C₂.right_data r hr).2.1 (C₁.left_data s hs).2.2.le)
  have hEndPhase₁ (e : Bool) : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ (if e then -r₁ else r₁))=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ) := by
    rw [hPhase₁]
    cases e <;> simp only [Bool.false_eq_true,↓reduceIte,neg_sq,hScale₁]
  have hEndPhase₂ (e : Bool) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ (if e then -r₂ else r₂))=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(((P^2)⁻¹:ℝ):ℂ) := by
    rw [hPhase₂]
    cases e <;> simp only [Bool.false_eq_true,↓reduceIte,neg_sq,hScale₂]
  have hCorners (e f : Bool) := dyson_small_ascent_residue_corner_bounds x ht hv₂ hv₁ hMass₂ hMass₁ rfl rfl
    k₂ k₁ hBand₂ hBand₁ hOrder hP hN hT hInv hb ha (by simpa only [abs_sub_comm] using hShift)
    (by simpa only [abs_sub_comm] using hCenters)
    (S₂ (if e then -r₂ else r₂)) (S₁ (if f then -r₁ else r₁)) (hUpper₂ _) (hUpper₁ _)
    (hEndPhase₂ e) (hEndPhase₁ f)
  constructor
  · rw [hPlain,C₂.left_end,C₁.right_start,abs_neg]
    exact (hCorners true false).1
  · rw [hExp,C₂.right_start,C₁.left_end]
    exact (Complex.abs_re_le_norm _).trans (hCorners false true).2

end
end AggarwalHuang
