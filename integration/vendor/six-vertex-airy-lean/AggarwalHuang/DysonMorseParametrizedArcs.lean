import AggarwalHuang.DysonMorseReparametrizedCount
import AggarwalHuang.DysonContourReparametrization

/-!
# Native Morse count arcs with their actual parameter derivatives
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped Interval ComplexConjugate

noncomputable section

def dysonMorseParametrizedRayArc {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (d : ℂ) (hd : ‖d‖=1)
    {a b : ℝ} (hab : a ≤ b) (ρ ρ' : ℝ → ℝ)
    (hρ : ContinuousOn ρ (Icc a b)) (hρ' : ContinuousOn ρ' (Icc a b))
    (hDρ : ∀ q ∈ Icc a b,HasDerivAt ρ (ρ' q) q)
    (hMapρ : MapsTo ρ (Icc a b) (Icc (-v/1600) (v/1600))) : DysonContourArc a b :=
  (dysonMorseRayArc x ht hv hMass G hG hSrc hTarget d hd).reparametrize hab
    (continuousOn_dysonMorse_inverse_ray_velocity x ht hv hMass hSrc hTarget d hd)
    (fun q hq => hasDerivAt_dysonMorse_inverse_ray x ht hv hMass hG hSrc hTarget d hd
      (abs_le.mpr ⟨by simpa only [neg_div] using hq.1,hq.2⟩))
    ρ ρ' hρ hρ' hDρ hMapρ

theorem DysonContourArc.integral_integral_eq_iterated {a b c d : ℝ}
    (γ : DysonContourArc c d) (δ : DysonContourArc a b) (f : ℂ → ℂ → ℂ) :
    γ.integral (fun z => δ.integral (fun w => f w z)) =
      ∫ r in c..d,∫ q in a..b,γ.velocity r*δ.velocity q*f (δ.path q) (γ.path r) := by
  unfold DysonContourArc.integral
  simp_rw [←intervalIntegral.integral_const_mul]
  congr 1
  funext r
  congr 1
  funext q
  ring

theorem norm_dysonMorseParametrizedRayArc_count_integrals_le {n : ℕ} [Nonempty (Fin n)]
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
    let δ := dysonMorseParametrizedRayArc x ht hv hMass G hG hSrc hTarget b hb ha ρ ρ' hρ hρ' hDρ hMapρ
    let γ := dysonMorseParametrizedRayArc x ht hv hMass G hG hSrc hTarget c hc hb' σ σ' hσ hσ' hDσ hMapσ
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ‖γ.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))‖ ≤ 8*Real.pi ∧
      ‖γ.conjugate.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))‖ ≤ 8*Real.pi := by
  intro δ γ F
  have hSame : γ.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z))) =
      ∫ r in b₁..b₂,σ' r • (∫ q in a₁..a₂,ρ' q • dysonMorseLocalCountIntegrand x t u v G b c (ρ q,σ r)) := by
    rw [γ.integral_integral_eq_iterated δ]
    simp only [real_smul]
    simp_rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hb'] at hr
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le ha] at hq
    dsimp only
    rw [dysonMorseLocalCountIntegrand_eq_actual x ht hv G hSrc hTarget b c hb hc
      (p := (ρ q,σ r)) ⟨hMapρ hq,hMapσ hr⟩]
    dsimp only [δ,γ,dysonMorseParametrizedRayArc,dysonMorseRayArc,DysonContourArc.reparametrize,
      Function.comp_def,F]
    ring
  have hCross : γ.conjugate.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z))) =
      ∫ r in b₁..b₂,σ' r • (∫ q in a₁..a₂,ρ' q • dysonMorseCrossLocalCountIntegrand x t u v G b c (ρ q,σ r)) := by
    rw [γ.conjugate.integral_integral_eq_iterated δ]
    simp only [real_smul]
    simp_rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hb'] at hr
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le ha] at hq
    dsimp only
    rw [dysonMorseCrossLocalCountIntegrand_eq_actual x ht hv G hSrc hTarget b c hb hc
      (p := (ρ q,σ r)) ⟨hMapρ hq,hMapσ hr⟩]
    dsimp only [δ,γ,dysonMorseParametrizedRayArc,dysonMorseRayArc,DysonContourArc.reparametrize,
      DysonContourArc.conjugate,Function.comp_def,F]
    simp only [map_mul,Complex.conj_ofReal]
    ring
  constructor
  · rw [hSame]
    exact norm_reparametrized_dysonMorseLocalCount_le x ht hv hMass G hG hSrc hTarget
      b c hb hc hOrth hDes hAsc ha hb' ρ ρ' σ σ' hρ hρ' hDρ hMapρ hσ hσ' hDσ hMapσ hInjσ
  · rw [hCross]
    exact norm_reparametrized_dysonMorseCrossLocalCount_le x ht hv hMass G hG hSrc hTarget
      b c hb hc hDes hAsc ha hb' ρ ρ' σ σ' hρ hρ' hDρ hMapρ hσ hσ' hDσ hMapσ hInjσ

end
end AggarwalHuang
