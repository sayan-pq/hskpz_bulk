import AggarwalHuang.DysonMorseLocalRegions
import AggarwalHuang.DysonTwoSaddleLocalAffineIntegral

/-!
# Local Morse count bounds on arbitrarily oriented parameter subintervals
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

theorem norm_iterated_integral_le_of_square_region_bounds {l u K : ℝ}
    (f : ℝ × ℝ → ℂ)
    (hRegion : ∀ {R : Set (ℝ × ℝ)},MeasurableSet R → R ⊆ (Icc l u) ×ˢ (Icc l u) →
      IntegrableOn f R ((volume : Measure ℝ).prod volume) ∧
        ‖∫ p : ℝ × ℝ in R,f p ∂((volume : Measure ℝ).prod volume)‖ ≤ K)
    {a b c d : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (hc : c ∈ Icc l u) (hd : d ∈ Icc l u) :
    ‖∫ r in c..d,∫ q in a..b,f (q,r)‖ ≤ K := by
  have hOrdered {a b c d : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
      (hc : c ∈ Icc l u) (hd : d ∈ Icc l u) (hab : a ≤ b) (hcd : c ≤ d) :
      ‖∫ r in c..d,∫ q in a..b,f (q,r)‖ ≤ K := by
    have hR : MeasurableSet ((Icc a b) ×ˢ (Icc c d)) := measurableSet_Icc.prod measurableSet_Icc
    have hSubset : (Icc a b) ×ˢ (Icc c d) ⊆ (Icc l u) ×ˢ (Icc l u) := by
      intro p hp
      exact ⟨⟨ha.1.trans hp.1.1,hp.1.2.trans hb.2⟩,⟨hc.1.trans hp.2.1,hp.2.2.trans hd.2⟩⟩
    obtain ⟨hI,hB⟩ := hRegion hR hSubset
    have hEq := integral_indicator_rectangle_eq_iterated_interval_symm hab hcd f
      ((integrable_indicator_iff hR).mpr hI)
    rw [integral_indicator hR] at hEq
    rw [←hEq]
    exact hB
  rcases le_total a b with hab | hab
  · rcases le_total c d with hcd | hcd
    · exact hOrdered ha hb hc hd hab hcd
    · rw [intervalIntegral.integral_symm d c,norm_neg]
      exact hOrdered ha hb hd hc hab hcd
  · rcases le_total c d with hcd | hcd
    · simp_rw [intervalIntegral.integral_symm b a,intervalIntegral.integral_neg,norm_neg]
      exact hOrdered hb ha hc hd hab hcd
    · simp_rw [intervalIntegral.integral_symm b a,intervalIntegral.integral_neg,norm_neg]
      rw [intervalIntegral.integral_symm d c,norm_neg]
      exact hOrdered hb ha hd hc hab hcd

theorem norm_iterated_dysonMorseLocalCount_subintervals_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hOrth : b=I*c)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ∈ Icc (-v/1600) (v/1600)) (ha₂ : a₂ ∈ Icc (-v/1600) (v/1600))
    (hb₁ : b₁ ∈ Icc (-v/1600) (v/1600)) (hb₂ : b₂ ∈ Icc (-v/1600) (v/1600)) :
    ‖∫ r in b₁..b₂,∫ q in a₁..a₂,dysonMorseLocalCountIntegrand x t u v G b c (q,r)‖ ≤ 8*Real.pi :=
  norm_iterated_integral_le_of_square_region_bounds _
    (fun hR hSubset => norm_integral_region_dysonMorseLocalCount_le x ht hv hMass G hG hSrc hTarget
      b c hb hc hOrth hDes hAsc hR hSubset) ha₁ ha₂ hb₁ hb₂

theorem norm_iterated_dysonMorseCrossLocalCount_subintervals_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ∈ Icc (-v/1600) (v/1600)) (ha₂ : a₂ ∈ Icc (-v/1600) (v/1600))
    (hb₁ : b₁ ∈ Icc (-v/1600) (v/1600)) (hb₂ : b₂ ∈ Icc (-v/1600) (v/1600)) :
    ‖∫ r in b₁..b₂,∫ q in a₁..a₂,dysonMorseCrossLocalCountIntegrand x t u v G b c (q,r)‖ ≤ 8*Real.pi :=
  norm_iterated_integral_le_of_square_region_bounds _
    (fun hR hSubset => norm_integral_region_dysonMorseCrossLocalCount_le x ht hv hMass G hG hSrc hTarget
      b c hb hc hDes hAsc hR hSubset) ha₁ ha₂ hb₁ hb₂

end
end AggarwalHuang
