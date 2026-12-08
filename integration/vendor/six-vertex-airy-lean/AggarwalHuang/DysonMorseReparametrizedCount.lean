import AggarwalHuang.DysonMorseCountSections
import AggarwalHuang.BoundedKernelDoubleSubstitution

/-!
# Source-independent count bounds after genuine local changes of parameter
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

theorem norm_reparametrized_dysonMorseLocalCount_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hOrth : b=I*c)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb' : b₁ ≤ b₂)
    (ρ ρ' σ σ' : ℝ → ℝ)
    (hρ : ContinuousOn ρ (Icc a₁ a₂)) (hρ' : ContinuousOn ρ' (Icc a₁ a₂))
    (hDρ : ∀ q ∈ Icc a₁ a₂,HasDerivAt ρ (ρ' q) q)
    (hMapρ : MapsTo ρ (Icc a₁ a₂) (Icc (-v/1600) (v/1600)))
    (hσ : ContinuousOn σ (Icc b₁ b₂)) (hσ' : ContinuousOn σ' (Icc b₁ b₂))
    (hDσ : ∀ r ∈ Icc b₁ b₂,HasDerivAt σ (σ' r) r)
    (hMapσ : MapsTo σ (Icc b₁ b₂) (Icc (-v/1600) (v/1600)))
    (hInjσ : InjOn σ (Icc b₁ b₂)) :
    ‖∫ r in b₁..b₂,σ' r • (∫ q in a₁..a₂,ρ' q •
      dysonMorseLocalCountIntegrand x t u v G b c (ρ q,σ r))‖ ≤ 8*Real.pi := by
  have hCont := continuousOn_dysonMorseLocalCount_off_origin x ht hv hMass G hG hSrc hTarget b c hb hc hOrth
  have hBound (p : ℝ × ℝ) (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
      ‖dysonMorseLocalCountIntegrand x t u v G b c p‖ ≤ 4*‖dysonSaddleHessian x u v‖ :=
    norm_dysonMorseLocalCountIntegrand_le_four_norm_hessian x ht hv hMass G hG hSrc hTarget
      b c hb hc hOrth hDes hAsc hp
  rw [intervalIntegral_double_comp_smul_of_bounded_off_origin ha hb' hCont hBound
    ρ ρ' σ σ' hρ hρ' hDρ hMapρ hσ hσ' hDσ hMapσ hInjσ]
  exact norm_iterated_dysonMorseLocalCount_subintervals_le x ht hv hMass G hG hSrc hTarget
    b c hb hc hOrth hDes hAsc (hMapρ ⟨le_rfl,ha⟩) (hMapρ ⟨ha,le_rfl⟩)
      (hMapσ ⟨le_rfl,hb'⟩) (hMapσ ⟨hb',le_rfl⟩)

theorem norm_reparametrized_dysonMorseCrossLocalCount_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb' : b₁ ≤ b₂)
    (ρ ρ' σ σ' : ℝ → ℝ)
    (hρ : ContinuousOn ρ (Icc a₁ a₂)) (hρ' : ContinuousOn ρ' (Icc a₁ a₂))
    (hDρ : ∀ q ∈ Icc a₁ a₂,HasDerivAt ρ (ρ' q) q)
    (hMapρ : MapsTo ρ (Icc a₁ a₂) (Icc (-v/1600) (v/1600)))
    (hσ : ContinuousOn σ (Icc b₁ b₂)) (hσ' : ContinuousOn σ' (Icc b₁ b₂))
    (hDσ : ∀ r ∈ Icc b₁ b₂,HasDerivAt σ (σ' r) r)
    (hMapσ : MapsTo σ (Icc b₁ b₂) (Icc (-v/1600) (v/1600)))
    (hInjσ : InjOn σ (Icc b₁ b₂)) :
    ‖∫ r in b₁..b₂,σ' r • (∫ q in a₁..a₂,ρ' q •
      dysonMorseCrossLocalCountIntegrand x t u v G b c (ρ q,σ r))‖ ≤ 8*Real.pi := by
  have hCont : ContinuousOn (dysonMorseCrossLocalCountIntegrand x t u v G b c)
      (((Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) \ {(0,0)}) :=
    (continuousOn_dysonMorseCrossLocalCount x ht hv hMass G hG hSrc hTarget b c hb hc).mono diff_subset
  have hBound (p : ℝ × ℝ) (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
      ‖dysonMorseCrossLocalCountIntegrand x t u v G b c p‖ ≤ 4*‖dysonSaddleHessian x u v‖ :=
    norm_dysonMorseCrossLocalCountIntegrand_le_four_norm_hessian x ht hv hMass G hG hSrc hTarget
      b c hb hc hDes hAsc hp
  rw [intervalIntegral_double_comp_smul_of_bounded_off_origin ha hb' hCont hBound
    ρ ρ' σ σ' hρ hρ' hDρ hMapρ hσ hσ' hDσ hMapσ hInjσ]
  exact norm_iterated_dysonMorseCrossLocalCount_subintervals_le x ht hv hMass G hG hSrc hTarget
    b c hb hc hDes hAsc (hMapρ ⟨le_rfl,ha⟩) (hMapρ ⟨ha,le_rfl⟩)
      (hMapσ ⟨le_rfl,hb'⟩) (hMapσ ⟨hb',le_rfl⟩)

end
end AggarwalHuang
