import AggarwalHuang.DysonRealCappedFarArcs
import AggarwalHuang.DysonMixedAscentSmallTailCuts
import AggarwalHuang.DysonResidueRadialCutoff

/-! # Actual source data give real-capped far arcs on strict graph sides -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

theorem dyson_source_far_radial_strict_graph_sides {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P B : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : VerticalGraph) (hBound : ∀ y, |(G.path y).re| ≤ B)
    (hGraph : ∀ y, 0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im =
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S : ℝ → ℂ) (hCont : Continuous S) (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) :
    let rFar := dysonResidueRadialCutoff x u₂ v₂ P
    0 < rFar ∧
      (∀ r,r ≤ -rFar → (S r).re < (G.path (S r).im).re) ∧
      (∀ r,rFar ≤ r → (G.path (S r).im).re < (S r).re) := by
  intro rFar
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  obtain ⟨hRadius,hScale⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hData (r : ℝ) (hSq : rFar^2 ≤ r^2) :
      ((G.path (S r).im).re < (S r).re ↔ 0 < r) ∧
      (G.path (S r).im).re ≠ (S r).re := by
    have hCut : ((P^2)⁻¹/1000) ≤ ‖dysonSaddleHessian x u₂ v₂‖*r^2/2 := by
      have h := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u₂ v₂))
      have hε := (inverse_square_phase_cutoff_mem hP1).1
      nlinarith only [h,hScale,hε]
    exact ⟨dyson_mixed_radial_graph_rightCut_iff_pos_of_thousandth_cutoff x ht hv₁ hv₂ hMass₁ hMass₂
        hP hN hT hInv hA hAP hX ha hb hShift G hBound hGraph S hCont hUpper hPhase hRight hLeft hCut,
      dyson_mixed_radial_graph_ne_of_thousandth_cutoff x ht hv₁ hv₂ hMass₁ hMass₂
        hP hN hT hInv hA hAP hX ha hb hShift G hGraph S hUpper hPhase hCut⟩
  refine ⟨hRadius,?_,?_⟩
  · intro r hr
    have hSq : rFar^2 ≤ r^2 := by
      have hOrder : rFar ≤ -r := by linarith only [hr]
      have h := (sq_le_sq₀ hRadius.le (by linarith only [hr,hRadius] : 0 ≤ -r)).mpr hOrder
      simpa only [neg_sq] using h
    have h := hData r hSq
    have hNot : ¬(G.path (S r).im).re < (S r).re := by
      intro hPos
      have hR := h.1.mp hPos
      linarith only [hr,hRadius,hR]
    exact lt_of_le_of_ne (not_lt.mp hNot) h.2.symm
  · intro r hr
    have hSq : rFar^2 ≤ r^2 := (sq_le_sq₀ hRadius.le (hRadius.le.trans hr)).mpr hr
    exact (hData r hSq).1.mpr (hRadius.trans_le hr)

theorem eventually_exists_dyson_source_real_capped_far_arcs {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P B : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : VerticalGraph) (hBound : ∀ y, |(G.path y).re| ≤ B)
    (hGraph : ∀ y, 0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im =
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) :
    let rFar := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ᶠ T : ℝ in atTop,rFar ≤ T ∧
      (∃ L : DysonContourArc (-T-1) (-rFar),
        L.path (-T-1)=((S (-T)).re:ℂ) ∧ L.path (-rFar)=S (-rFar) ∧
        (∀ q ∈ Icc (-T-1) (-rFar),0 ≤ (L.path q).im ∧ (L.path q).re < (G.path (L.path q).im).re) ∧
        (∀ q ∈ Icc (-T-1) (-T),L.path q=
          verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)) ∧
        ∀ q ∈ Icc (-T) (-rFar),L.path q=S q) ∧
      (∃ R : DysonContourArc rFar (T+1),
        R.path rFar=S rFar ∧ R.path (T+1)=((S T).re:ℂ) ∧
        (∀ q ∈ Icc rFar (T+1),0 ≤ (R.path q).im ∧ (G.path (R.path q).im).re < (R.path q).re) ∧
        (∀ q ∈ Icc rFar T,R.path q=S q) ∧
        ∀ q ∈ Icc T (T+1),R.path q=
          verticalLinePoint (S T).re (affineIntervalParameter (S T).im 0 T (T+1) q)) := by
  intro rFar
  obtain ⟨hRadius,hLeftSide,hRightSide⟩ := dyson_source_far_radial_strict_graph_sides x ht hv₁ hv₂ hMass₁ hMass₂
    hP hN hT hInv hA hAP hX ha hb hShift G hBound hGraph S hDiff.continuous hUpper hPhase hRight hLeft
  have hL := hLeft.comp tendsto_neg_atTop_atBot
  filter_upwards [eventually_ge_atTop rFar,hRight.eventually (eventually_gt_atTop B),
    hL.eventually (eventually_lt_atBot (-B))] with T hT hRightFar hLeftFar
  obtain ⟨L,hLStart,hLEnd,hLData,hLCap,hLRadial⟩ := exists_left_real_capped_far_arc G hBound S hDiff hVel
    hUpper rFar T hT hLeftFar hLeftSide
  obtain ⟨R,hRStart,hREnd,hRData,hRRadial,hRCap⟩ := exists_right_real_capped_far_arc G hBound S hDiff hVel
    hUpper rFar T hT hRightFar hRightSide
  exact ⟨hT,⟨L,hLStart,hLEnd,hLData,hLCap,hLRadial⟩,⟨R,hRStart,hREnd,hRData,hRRadial,hRCap⟩⟩

theorem eventually_exists_dyson_source_simultaneous_real_capped_far_arcs {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P B B₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁ = t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂ = t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (G : VerticalGraph) (hBound : ∀ y, |(G.path y).re| ≤ B)
    (hGraph : ∀ y, 0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im =
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (G₂ : VerticalGraph) (hBound₂ : ∀ y,|(G₂.path y).re| ≤ B₂)
    (hGraph₂ : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G₂.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (G₂.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).re)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hVel : Continuous (deriv S)) (hUpper : ∀ r, 0 < (S r).im)
    (hPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S r) =
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot) :
    let rFar := dysonResidueRadialCutoff x u₂ v₂ P
    ∀ᶠ T : ℝ in atTop,rFar ≤ T ∧
      ∃ L : DysonContourArc (-T-1) (-rFar),∃ R : DysonContourArc rFar (T+1),
        L.path (-T-1)=((S (-T)).re:ℂ) ∧ L.path (-rFar)=S (-rFar) ∧
        R.path rFar=S rFar ∧ R.path (T+1)=((S T).re:ℂ) ∧
        (∀ q ∈ Icc (-T-1) (-rFar),0 ≤ (L.path q).im ∧
          (L.path q).re < (G.path (L.path q).im).re ∧ (L.path q).re < (G₂.path (L.path q).im).re) ∧
        (∀ q ∈ Icc rFar (T+1),0 ≤ (R.path q).im ∧
          (G.path (R.path q).im).re < (R.path q).re ∧ (G₂.path (R.path q).im).re < (R.path q).re) ∧
        (∀ q ∈ Icc (-T-1) (-T),L.path q=
          verticalLinePoint (S (-T)).re (affineIntervalParameter 0 (S (-T)).im (-T-1) (-T) q)) ∧
        (∀ q ∈ Icc (-T) (-rFar),L.path q=S q) ∧
        (∀ q ∈ Icc rFar T,R.path q=S q) ∧
        ∀ q ∈ Icc T (T+1),R.path q=
          verticalLinePoint (S T).re (affineIntervalParameter (S T).im 0 T (T+1) q) := by
  intro rFar
  have hOne := eventually_exists_dyson_source_real_capped_far_arcs x ht hv₁ hv₂ hMass₁ hMass₂
    hP hN hT hInv hA hAP hX ha hb hShift G hBound hGraph S hDiff hVel hUpper hPhase hRight hLeft
  obtain ⟨_,hLeftSide₂,hRightSide₂⟩ := dyson_source_far_radial_strict_graph_sides x ht hv₂ hv₂ hMass₂ hMass₂
    hP hN hT hInv hA hAP hX hb hb (by simp only [sub_self,abs_zero];positivity)
    G₂ hBound₂ hGraph₂ S hDiff.continuous hUpper hPhase hRight hLeft
  have hL := hLeft.comp tendsto_neg_atTop_atBot
  filter_upwards [hOne,hRight.eventually (eventually_gt_atTop B₂),
    hL.eventually (eventually_lt_atBot (-B₂))] with T hOne hRightFar hLeftFar
  obtain ⟨hOrder,⟨L,hLStart,hLEnd,hLData,hLCap,hLRadial⟩,⟨R,hRStart,hREnd,hRData,hRRadial,hRCap⟩⟩ := hOne
  have hL₂ := left_real_capped_far_arc_strict_side_of_pieces G₂ hBound₂ S rFar T L
    hLeftFar hLeftSide₂ hLCap hLRadial
  have hR₂ := right_real_capped_far_arc_strict_side_of_pieces G₂ hBound₂ S rFar T R
    hRightFar hRightSide₂ hRRadial hRCap
  exact ⟨hOrder,L,R,hLStart,hLEnd,hRStart,hREnd,
    fun q hq => ⟨(hLData q hq).1,(hLData q hq).2,hL₂ q hq⟩,
    fun q hq => ⟨(hRData q hq).1,(hRData q hq).2,hR₂ q hq⟩,
    hLCap,hLRadial,hRRadial,hRCap⟩

end
end AggarwalHuang
