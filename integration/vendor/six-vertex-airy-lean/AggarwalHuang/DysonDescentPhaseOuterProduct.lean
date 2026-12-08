import AggarwalHuang.DysonDescentPhaseCycleProduct
import AggarwalHuang.OuterVerticalProductRegroup
import AggarwalHuang.PhaseIntegralProductBound

/-! # The actual two descent phase integrals inside the ascent phase integral -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section

def dysonAscentPhasePairFactor {n : ℕ} (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (f₁ f₂ : Bool) (p : ℝ×ℝ) : ℂ :=
  let z₁ := positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1
  let z₂ := positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2
  dysonConjugateIf f₁ ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z₁)⁻¹)*
    dysonConjugateIf f₂ ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) z₂)⁻¹)/
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂) (dysonConjugateIf f₁ z₁)*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₁ v₁) (dysonConjugateIf f₂ z₂))

def dysonDescentPhaseOuterProduct {n : ℕ} (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (e₁ e₂ f₁ f₂ : Bool) (p : ℝ×ℝ) : ℂ :=
  let z₁ := positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1
  let z₂ := positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2
  dysonAscentPhasePairFactor x t u₁ v₁ u₂ v₂ Z₁ Z₂ f₁ f₂ p*
    (∫ q in Ioi (0:ℝ),dysonSignedDescentTwoPolePhaseIntegrand x t u₁ v₁ W₁ z₁ z₂ e₁ f₁ f₂ q)*
    (∫ q in Ioi (0:ℝ),dysonSignedDescentTwoPolePhaseIntegrand x t u₂ v₂ W₂ z₁ z₂ e₂ f₁ f₂ q)

set_option maxHeartbeats 1000000 in
theorem dyson_descent_phase_outer_product_integrable_integral_norm_le {n : ℕ}
    (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (e₁ e₂ f₁ f₂ : Bool)
    (hCycle : Integrable (dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e₁ e₂ f₁ f₂)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioi 0)) |>.prod
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))))) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let F := dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e₁ e₂ f₁ f₂
    let K := dysonDescentPhaseOuterProduct x t u₁ v₁ u₂ v₂ W₁ W₂ Z₁ Z₂ e₁ e₂ f₁ f₂
    Integrable K (μ.prod μ) ∧
      (∫ p,‖K p‖ ∂μ.prod μ) ≤ (∫ p,‖F p‖ ∂(μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,K p ∂μ.prod μ)=(∫ p,F p ∂(μ.prod μ).prod (μ.prod μ)) := by
  intro μ F K
  let C := dysonAscentPhasePairFactor x t u₁ v₁ u₂ v₂ Z₁ Z₂ f₁ f₂
  let A := fun (p : ℝ×ℝ) q => dysonSignedDescentTwoPolePhaseIntegrand x t u₁ v₁ W₁
    (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1)
    (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2) e₁ f₁ f₂ q
  let B := fun (p : ℝ×ℝ) q => dysonSignedDescentTwoPolePhaseIntegrand x t u₂ v₂ W₂
    (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1)
    (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2) e₂ f₁ f₂ q
  let L := fun p : (ℝ×ℝ)×(ℝ×ℝ) => C p.1*A p.1 p.2.1*B p.1 p.2.2
  let T := fun p : (ℝ×ℝ)×(ℝ×ℝ) => F ((p.2.1,p.1.1),(p.2.2,p.1.2))
  have hDomain : ∀ᵐ p : (ℝ×ℝ)×(ℝ×ℝ) ∂(μ.prod μ).prod (μ.prod μ),
      0 < p.1.1 ∧ 0 < p.1.2 ∧ 0 < p.2.1 ∧ 0 < p.2.2 := by
    dsimp only [μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_Ioi.prod measurableSet_Ioi).prod
      (measurableSet_Ioi.prod measurableSet_Ioi))] with p hp
    exact ⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2⟩
  have hEq : L =ᵐ[(μ.prod μ).prod (μ.prod μ)] T := by
    filter_upwards [hDomain] with p hp
    have h := dysonDescentPhaseCycleProduct_eq_signed_cycle x t u₁ v₁ u₂ v₂ W₁ W₂ Z₁ Z₂
      hWU₁ hWU₂ hZU₁ hZU₂ e₁ e₂ f₁ f₂ (p := ((p.2.1,p.1.1),(p.2.2,p.1.2))) ⟨⟨hp.2.2.1,hp.1⟩,⟨hp.2.2.2,hp.2.1⟩⟩
    calc
      L p=dysonDescentPhaseCycleProduct x t u₁ v₁ u₂ v₂ W₁ W₂ Z₁ Z₂ e₁ e₂ f₁ f₂
          ((p.2.1,p.1.1),(p.2.2,p.1.2)) := by
        dsimp only [L,C,A,B,dysonAscentPhasePairFactor,dysonDescentPhaseCycleProduct]
        ring
      _=T p := h
  have hT : Integrable T ((μ.prod μ).prod (μ.prod μ)) :=
    integrable_outerVerticalRegroup μ μ μ μ hCycle
  have hL : Integrable L ((μ.prod μ).prod (μ.prod μ)) := hT.congr hEq.symm
  have hNorm : (∫ p,‖L p‖ ∂(μ.prod μ).prod (μ.prod μ))=
      (∫ p,‖F p‖ ∂(μ.prod μ).prod (μ.prod μ)) := by
    calc
      _=(∫ p,‖T p‖ ∂(μ.prod μ).prod (μ.prod μ)) := integral_congr_ae (hEq.fun_comp norm)
      _=_ := (integral_outerVerticalRegroup μ μ μ μ (fun p => ‖F p‖)).symm
  have hOuter := integrable_outer_product_of_phase_integrals (μ.prod μ) μ μ C A B hL
  have hIntegral := integral_outer_product_of_phase_integrals_eq (μ.prod μ) μ μ C A B hL
  change Integrable K (μ.prod μ) ∧ (∫ p,‖K p‖ ∂μ.prod μ) ≤ _ at hOuter
  refine ⟨hOuter.1,hOuter.2.trans_eq hNorm,?_⟩
  calc
    _=∫ p,L p ∂(μ.prod μ).prod (μ.prod μ) := hIntegral
    _=∫ p,T p ∂(μ.prod μ).prod (μ.prod μ) := integral_congr_ae hEq
    _=_ := (integral_outerVerticalRegroup μ μ μ μ F).symm

end
end AggarwalHuang
