import AggarwalHuang.DysonMorseLocalRegularity
import AggarwalHuang.DysonMorseSubintervals
import AggarwalHuang.BoundedKernelSectionContinuity

/-!
# Continuous local count sections across the shared saddle
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

theorem norm_dysonMorseLocalCountIntegrand_le_four_norm_hessian {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hOrth : b=I*c)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {p : ℝ × ℝ} (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
    ‖dysonMorseLocalCountIntegrand x t u v G b c p‖ ≤ 4*‖dysonSaddleHessian x u v‖ := by
  have h := norm_dysonMorseLocalCountIntegrand_le x ht hv hMass G hG hSrc hTarget b c hb hc hOrth hDes hAsc hp
  have hExp : Real.exp (-(‖dysonSaddleHessian x u v‖/2)*(p.1^2+p.2^2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hPos : 0 ≤ (‖dysonSaddleHessian x u v‖/2)*(p.1^2+p.2^2) := by positivity
    linarith only [hPos]
  have hMul := mul_le_mul_of_nonneg_left hExp
    (show 0 ≤ 4*‖dysonSaddleHessian x u v‖ by positivity)
  exact h.trans (by simpa only [mul_one] using hMul)

theorem norm_dysonMorseCrossLocalCountIntegrand_le_four_norm_hessian {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {p : ℝ × ℝ} (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
    ‖dysonMorseCrossLocalCountIntegrand x t u v G b c p‖ ≤ 4*‖dysonSaddleHessian x u v‖ := by
  have h := norm_dysonMorseCrossLocalCountIntegrand_le x ht hv hMass G hG hSrc hTarget b c hb hc hDes hAsc hp
  have hExp : Real.exp (-(‖dysonSaddleHessian x u v‖/2)*(p.1^2+p.2^2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hPos : 0 ≤ (‖dysonSaddleHessian x u v‖/2)*(p.1^2+p.2^2) := by positivity
    linarith only [hPos]
  have hMul := mul_le_mul_of_nonneg_left hExp
    (show 0 ≤ 4*‖dysonSaddleHessian x u v‖ by positivity)
  exact h.trans (by simpa only [mul_one] using hMul)

theorem continuousOn_dysonMorseLocalCount_section {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hOrth : b=I*c)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ Icc (-v/1600) (v/1600)) (ha₂ : a₂ ∈ Icc (-v/1600) (v/1600)) :
    ContinuousOn (fun r : ℝ => ∫ q in a₁..a₂,dysonMorseLocalCountIntegrand x t u v G b c (q,r))
      (Icc (-v/1600) (v/1600)) := by
  have hCont := continuousOn_dysonMorseLocalCount_off_origin x ht hv hMass G hG hSrc hTarget b c hb hc hOrth
  have hBound (p : ℝ × ℝ) (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
      ‖dysonMorseLocalCountIntegrand x t u v G b c p‖ ≤ 4*‖dysonSaddleHessian x u v‖ := by
    have h := norm_dysonMorseLocalCountIntegrand_le x ht hv hMass G hG hSrc hTarget b c hb hc hOrth hDes hAsc hp
    have hExp : Real.exp (-(‖dysonSaddleHessian x u v‖/2)*(p.1^2+p.2^2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hPos : 0 ≤ (‖dysonSaddleHessian x u v‖/2)*(p.1^2+p.2^2) := by positivity
      linarith only [hPos]
    have hMul := mul_le_mul_of_nonneg_left hExp
      (show 0 ≤ 4*‖dysonSaddleHessian x u v‖ by positivity)
    exact h.trans (by simpa only [mul_one] using hMul)
  exact continuousOn_intervalIntegral_of_bounded_off_origin hCont hBound ha₁ ha₂

theorem continuousOn_dysonMorseCrossLocalCount_section {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ Icc (-v/1600) (v/1600)) (ha₂ : a₂ ∈ Icc (-v/1600) (v/1600)) :
    ContinuousOn (fun r : ℝ => ∫ q in a₁..a₂,dysonMorseCrossLocalCountIntegrand x t u v G b c (q,r))
      (Icc (-v/1600) (v/1600)) := by
  have hCont : ContinuousOn (dysonMorseCrossLocalCountIntegrand x t u v G b c)
      (((Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) \ {(0,0)}) :=
    (continuousOn_dysonMorseCrossLocalCount x ht hv hMass G hG hSrc hTarget b c hb hc).mono diff_subset
  have hBound (p : ℝ × ℝ) (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
      ‖dysonMorseCrossLocalCountIntegrand x t u v G b c p‖ ≤ 4*‖dysonSaddleHessian x u v‖ := by
    have h := norm_dysonMorseCrossLocalCountIntegrand_le x ht hv hMass G hG hSrc hTarget b c hb hc hDes hAsc hp
    have hExp : Real.exp (-(‖dysonSaddleHessian x u v‖/2)*(p.1^2+p.2^2)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hPos : 0 ≤ (‖dysonSaddleHessian x u v‖/2)*(p.1^2+p.2^2) := by positivity
      linarith only [hPos]
    have hMul := mul_le_mul_of_nonneg_left hExp
      (show 0 ≤ 4*‖dysonSaddleHessian x u v‖ by positivity)
    exact h.trans (by simpa only [mul_one] using hMul)
  exact continuousOn_intervalIntegral_of_bounded_off_origin hCont hBound ha₁ ha₂

end
end AggarwalHuang
