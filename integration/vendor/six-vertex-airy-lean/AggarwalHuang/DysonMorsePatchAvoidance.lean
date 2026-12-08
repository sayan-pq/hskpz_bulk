import AggarwalHuang.DysonMorseContourPatching
import AggarwalHuang.DysonMorseInverseBounds

/-!
# The local contour straightening preserves separation of the actual contours
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dysonMorseCoordinate_core_bounds {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    {w : ℂ} (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/4000) :
    w ∈ G.source ∧ ‖dysonSaddleMorseCoordinate x t u v w‖ ≤ v/1600 ∧
      G.symm (dysonSaddleMorseCoordinate x t u v w) = w := by
  let s := (u:ℂ)+(v:ℂ)*I
  let C := dysonSaddleMorseCoordinate x t u v
  have hW : w ∈ Metric.ball s (v/400) := by
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [hw,hv]
  have hS : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
  obtain ⟨hDiff,hZero,hId,hBound⟩ := dysonSaddleMorseCoordinate_properties x ht hv hMass
  change C s = 0 at hZero
  have hUpper := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hS hW).1
  change ‖C w-C s‖ ≤ (9/8:ℝ)*‖w-s‖ at hUpper
  rw [hZero,sub_zero] at hUpper
  have hWsrc : w ∈ G.source := by rw [hSrc]; exact hW
  refine ⟨hWsrc,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 9/8)
    change ‖C w‖ ≤ _
    linarith only [hUpper,h,hv]
  · have h := G.left_inv hWsrc
    rw [hG] at h
    exact h

/-- A strict phase gap makes every pair of points in the two deformations
separate. Thus the simple pole is never crossed during the local straightening. -/
theorem dysonMorse_patches_ne_of_phase_gap {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    (ζ η : ℂ) (hζ : ‖ζ‖ ≤ v/1600) (hη : ‖η‖ ≤ v/1600)
    (hGap : (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.symm ζ)).re <
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (G.symm η)).re)
    {θ κ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hκ : κ ∈ Icc (0:ℝ) 1) :
    dysonMorseDescentPatch G c ζ θ ≠ dysonMorseAscentPatch G c η κ := by
  obtain ⟨hDC,hDOne,hDZero,hD⟩ := dysonMorse_descent_patch x ht hv hMass G hG hSrc hTarget c hc hAsc ζ hζ
  obtain ⟨hAC,hAOne,hAZero,hA⟩ := dysonMorse_ascent_patch x ht hv hMass G hG hSrc hTarget c hc hAsc η hη
  have hD' := (hD θ hθ).2
  have hA' := (hA κ hκ).2
  intro he
  rw [he] at hD'
  linarith only [hD',hA',hGap]

/-- The original global vertical descent contour and actual characteristic
ascent contour can both be straightened in the core disk without meeting away
from the saddle. This discharges the local pole-avoidance condition for their
count-contour deformation. -/
theorem dysonMorse_actual_contours_patch_ne {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    {q : ℝ} (hq : 0 < q) (hne : q ≠ v)
    (hW : ‖((u:ℂ)+(q:ℂ)*I)-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/4000)
    (a : ℝ)
    (hZ : ‖stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (a:ℂ)-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/4000)
    {θ κ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hκ : κ ∈ Icc (0:ℝ) 1) :
    let C := dysonSaddleMorseCoordinate x t u v
    let W := (u:ℂ)+(q:ℂ)*I
    let Z := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (a:ℂ)
    dysonMorseDescentPatch G c (C W) θ ≠ dysonMorseAscentPatch G c (C Z) κ := by
  intro C W Z
  let s := (u:ℂ)+(v:ℂ)*I
  let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
  obtain ⟨hWS,hCW,hWInv⟩ := dysonMorseCoordinate_core_bounds x ht hv hMass G hG hSrc hW
  obtain ⟨hZS,hCZ,hZInv⟩ := dysonMorseCoordinate_core_bounds x ht hv hMass G hG hSrc hZ
  have hVert := re_finiteDysonPhase_vertical_gaussian_le x (E := dysonGraphEdge t x u v) ht hv hMass hq
  have hStrict : -(v^2*dysonHeightMassSq x u v/64)*(q-v)^2 < 0 := by
    have hJ := dysonHeightMassSq_pos x u hv
    have hQ := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hQ
  have hPV : (P W).re < (P s).re := by
    have h := hVert.trans_lt hStrict
    have he : (P W).re-(P s).re < 0 := by simpa only [P,W,s,mul_comm] using h
    linarith only [he]
  have hAscent := re_finiteDysonPhase_boundary_subordination_min_at x ht (dysonGraphEdge t x u v) a
  dsimp only at hAscent
  rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass] at hAscent
  have hPA : (P s).re ≤ (P Z).re := by simpa only [P,s,Z,stieltjesSpectralPoint,mul_comm] using hAscent
  apply dysonMorse_patches_ne_of_phase_gap x ht hv hMass G hG hSrc hTarget c hc hAsc (C W) (C Z) hCW hCZ _ hθ hκ
  rw [hWInv,hZInv]
  exact hPV.trans_le hPA

end
end AggarwalHuang
