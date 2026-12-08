import AggarwalHuang.DysonMeanBoundOfRadialCore
import AggarwalHuang.DysonCanonicalDescentCount

/-!
# The general-source half-quantile mean bound is proved from actual contours
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 1300000

theorem dyson_mean_count_prefactor_le_one : (2:ℝ)*(4*Real.pi^2)⁻¹ ≤ 1 := by
  have hDen : 0 < 4*Real.pi^2 := by positivity
  change (2:ℝ)/(4*Real.pi^2) ≤ 1
  apply (div_le_one hDen).mpr
  nlinarith only [Real.pi_gt_three]

theorem abs_dysonCountMean_halfPhase_error_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : StrictMono x) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P) :
    |deformedDysonCountMean t x (dysonGraphEdge t x u v)-((k:ℝ)+1/2)| ≤
      24*(Real.log 768+6*Real.log P)+312 := by
  obtain ⟨γ,L,M,hL,hM,hSaddle,hSource,hReflect,hVelReflect,hImage,hBound,hVel,hVelocity,hCoreBound⟩ :=
    exists_dyson_descent_graph_with_radial_count_bound x ht hv hMass k hHalf hA hX hP hN hT hInvT hAP hE
  obtain ⟨S,hDiff,hDeriv,hZero,hUpper,hPhase,hRight,hLeft,hArcs⟩ :=
    exists_dyson_global_oriented_radial_ascent x ht hv hMass k hHalf
  let K := 24*(Real.log 768+6*Real.log P)+312
  have hCore : ∀ a b : ℝ,a < 0 → 0 < b →
      |((c1DysonContourArc S hDiff hDeriv a b).integral
        (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) γ)).re| ≤ K :=
    hCoreBound S hDiff hDeriv hZero hUpper hPhase
  have hMean := abs_dysonCountMean_halfPhase_le_of_radialCore_bound x hx ht hv hMass k hHalf γ
    hBound hVel hVelocity hReflect hSaddle (fun y hy => (hImage y hy).2)
    S hDiff hDeriv hZero hUpper hPhase hRight hLeft hCore
  have hK : 0 ≤ K := by
    have hLog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 768)
    have hLogP := Real.log_nonneg hP
    dsimp only [K]
    linarith only [hLog,hLogP]
  exact hMean.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right dyson_mean_count_prefactor_le_one hK)

theorem abs_dysonCountMean_halfPhase_error_le_log_count {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : StrictMono x) {t u v A P D : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (hNlarge : 2 ≤ criticalCount m) (hD : 1 ≤ D) (hScale : P ≤ (criticalCount m)^D) :
    |deformedDysonCountMean t x (dysonGraphEdge t x u v)-((k:ℝ)+1/2)| ≤
      1152*D*Real.log (criticalCount m) := by
  exact (abs_dysonCountMean_halfPhase_error_le_commonCap x hx ht hv hMass k hHalf hA hX hP hN hT hInvT hAP hE).trans
    (dyson_radial_count_prefactor_le_count hNlarge (lt_of_lt_of_le zero_lt_one hP) hD hScale)

end

end AggarwalHuang
