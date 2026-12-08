import AggarwalHuang.DysonDescentTwoPolePhaseTransfer
import AggarwalHuang.DysonSignedSteepPhaseCycle
import AggarwalHuang.DysonSeparatedKernelIntegrability

/-! # The normalized product of the two actual descent phase kernels -/
namespace AggarwalHuang
open Set Complex
open scoped ComplexConjugate
noncomputable section

def dysonSignedDescentTwoPolePhaseIntegrand {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (W : C(Ioi (0:ℝ),ℂ)) (z₁ z₂ : ℂ) (eW e₁ e₂ : Bool) (q : ℝ) : ℂ :=
  dysonConjugateIf eW (dysonDescentTwoPolePhaseIntegrand x t u v W
    (dysonConjugateIf eW (dysonConjugateIf e₁ z₁))
    (dysonConjugateIf eW (dysonConjugateIf e₂ z₂)) q)

theorem dysonSignedDescentTwoPolePhaseIntegrand_eq {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (W : C(Ioi (0:ℝ),ℂ)) (z₁ z₂ : ℂ) (eW e₁ e₂ : Bool) (q : ℝ) :
    let w := positiveCurveExtension W (stieltjesSpectralPoint u v) q
    dysonSignedDescentTwoPolePhaseIntegrand x t u v W z₁ z₂ eW e₁ e₂ q=
      dysonConjugateIf eW (-(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹)*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) (dysonConjugateIf eW w)/
        ((dysonConjugateIf eW w-dysonConjugateIf e₁ z₁)*(dysonConjugateIf eW w-dysonConjugateIf e₂ z₂))) := by
  intro w
  cases eW
  · rfl
  · change conj ((-(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹)*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) w/
          ((w-conj (dysonConjugateIf e₁ z₁))*(w-conj (dysonConjugateIf e₂ z₂)))))=
      conj (-(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹)*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v) (conj w)/
          ((conj w-dysonConjugateIf e₁ z₁)*(conj w-dysonConjugateIf e₂ z₂)))
    rw [gaussianInverseHeatIntegrand_dyson_conj]
    simp only [map_mul,map_div₀,map_sub,Complex.conj_conj]

theorem dysonConjugateIf_ne_real_of_upper {w : ℂ} (hw : 0 < w.im) (e : Bool) (r : ℝ) :
    dysonConjugateIf e w ≠ (r:ℂ) := by
  cases e
  · intro h
    have hi := congrArg Complex.im h
    change w.im=0 at hi
    exact hw.ne' hi
  · intro h
    have hi := congrArg Complex.im h
    change -w.im=0 at hi
    linarith only [hi,hw]

def dysonDescentPhaseCycleProduct {n : ℕ} (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (e₁ e₂ f₁ f₂ : Bool) (p : ((ℝ×ℝ)×(ℝ×ℝ))) : ℂ :=
  let z₁ := positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1.2
  let z₂ := positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2.2
  dysonSignedDescentTwoPolePhaseIntegrand x t u₁ v₁ W₁ z₁ z₂ e₁ f₁ f₂ p.1.1*
    dysonSignedDescentTwoPolePhaseIntegrand x t u₂ v₂ W₂ z₁ z₂ e₂ f₁ f₂ p.2.1*
    dysonConjugateIf f₁ ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z₁)⁻¹)*
    dysonConjugateIf f₂ ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) z₂)⁻¹)/
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂) (dysonConjugateIf f₁ z₁)*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₁ v₁) (dysonConjugateIf f₂ z₂))

set_option maxHeartbeats 1000000 in
theorem dysonDescentPhaseCycleProduct_eq_signed_cycle {n : ℕ}
    (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (e₁ e₂ f₁ f₂ : Bool) {p : ((ℝ×ℝ)×(ℝ×ℝ))}
    (hp : p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) :
    dysonDescentPhaseCycleProduct x t u₁ v₁ u₂ v₂ W₁ W₂ Z₁ Z₂ e₁ e₂ f₁ f₂ p=
      dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
        W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e₁ e₂ f₁ f₂ p := by
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let w₁ := positiveCurveExtension W₁ (stieltjesSpectralPoint u₁ v₁) p.1.1
  let w₂ := positiveCurveExtension W₂ (stieltjesSpectralPoint u₂ v₂) p.2.1
  let z₁ := positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1.2
  let z₂ := positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2.2
  have hw₁ : 0 < w₁.im := by
    rw [show w₁=W₁ ⟨p.1.1,hp.1.1⟩ from positiveCurveExtension_of_pos W₁ _ hp.1.1]
    exact hWU₁ _
  have hw₂ : 0 < w₂.im := by
    rw [show w₂=W₂ ⟨p.2.1,hp.2.1⟩ from positiveCurveExtension_of_pos W₂ _ hp.2.1]
    exact hWU₂ _
  have hz₁ : 0 < z₁.im := by
    rw [show z₁=Z₁ ⟨p.1.2,hp.1.2⟩ from positiveCurveExtension_of_pos Z₁ _ hp.1.2]
    exact hZU₁ _
  have hz₂ : 0 < z₂.im := by
    rw [show z₂=Z₂ ⟨p.2.2,hp.2.2⟩ from positiveCurveExtension_of_pos Z₂ _ hp.2.2]
    exact hZU₂ _
  have hRatio : Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e₁ w₁)-
      finiteDysonPhase t b x (dysonConjugateIf f₁ z₁)+
      finiteDysonPhase t b x (dysonConjugateIf e₂ w₂)-
      finiteDysonPhase t a x (dysonConjugateIf f₂ z₂))=
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf e₁ w₁)*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf e₂ w₂))/
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₁ z₁)*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf f₂ z₂)) := by
    rw [show finiteDysonPhase t a x (dysonConjugateIf e₁ w₁)-finiteDysonPhase t b x (dysonConjugateIf f₁ z₁)+
        finiteDysonPhase t b x (dysonConjugateIf e₂ w₂)-finiteDysonPhase t a x (dysonConjugateIf f₂ z₂)=
      (finiteDysonPhase t a x (dysonConjugateIf e₁ w₁)-finiteDysonPhase t b x (dysonConjugateIf f₁ z₁))+
      (finiteDysonPhase t b x (dysonConjugateIf e₂ w₂)-finiteDysonPhase t a x (dysonConjugateIf f₂ z₂)) by ring,
      Complex.exp_add,
      exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t a b
        (fun i => dysonConjugateIf_ne_real_of_upper hw₁ e₁ (x i))
        (fun i => dysonConjugateIf_ne_real_of_upper hz₁ f₁ (x i)),
      exp_finiteDysonPhase_difference_eq_gaussianInverseHeat_ratio x t b a
        (fun i => dysonConjugateIf_ne_real_of_upper hw₂ e₂ (x i))
        (fun i => dysonConjugateIf_ne_real_of_upper hz₂ f₂ (x i))]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  dsimp only [dysonDescentPhaseCycleProduct]
  rw [dysonSignedDescentTwoPolePhaseIntegrand_eq,dysonSignedDescentTwoPolePhaseIntegrand_eq]
  unfold dysonSignedSteepPhaseCycle dysonSignedSteepPhaseCycleGradientFactor
  change _=_*Complex.exp (finiteDysonPhase t a x (dysonConjugateIf e₁ w₁)-
      finiteDysonPhase t b x (dysonConjugateIf f₁ z₁)+
      finiteDysonPhase t b x (dysonConjugateIf e₂ w₂)-
      finiteDysonPhase t a x (dysonConjugateIf f₂ z₂))/_
  rw [hRatio]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem dysonSignedSteepPhaseCycle_false_eq {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (p : ((ℝ×ℝ)×(ℝ×ℝ))) :
    dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ false false false false p=
      dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p := by
  have hExp : finiteDysonPhase t a x (positiveCurveExtension W₁ sₐ p.1.1)-
      finiteDysonPhase t b x (positiveCurveExtension Z₁ sᵦ p.1.2)+
      finiteDysonPhase t b x (positiveCurveExtension W₂ sᵦ p.2.1)-
      finiteDysonPhase t a x (positiveCurveExtension Z₂ sₐ p.2.2)=
    finiteDysonPhase t a x (positiveCurveExtension W₁ sₐ p.1.1)+
      finiteDysonPhase t b x (positiveCurveExtension W₂ sᵦ p.2.1)-
      finiteDysonPhase t b x (positiveCurveExtension Z₁ sᵦ p.1.2)-
      finiteDysonPhase t a x (positiveCurveExtension Z₂ sₐ p.2.2) := by ring
  unfold dysonSignedSteepPhaseCycle dysonSteepPhaseCycle
  change _*Complex.exp (finiteDysonPhase t a x (positiveCurveExtension W₁ sₐ p.1.1)-
      finiteDysonPhase t b x (positiveCurveExtension Z₁ sᵦ p.1.2)+
      finiteDysonPhase t b x (positiveCurveExtension W₂ sᵦ p.2.1)-
      finiteDysonPhase t a x (positiveCurveExtension Z₂ sₐ p.2.2))/_=_
  rw [hExp]
  rfl

theorem dyson_descent_twoPole_phase_product_eq_cycle {n : ℕ}
    (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    {p : ((ℝ×ℝ)×(ℝ×ℝ))}
    (hp : p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) :
    let z₁ := positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1.2
    let z₂ := positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2.2
    dysonDescentTwoPolePhaseIntegrand x t u₁ v₁ W₁ z₁ z₂ p.1.1*
      dysonDescentTwoPolePhaseIntegrand x t u₂ v₂ W₂ z₁ z₂ p.2.1*
      (deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z₁)⁻¹*
      (deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) z₂)⁻¹/
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂) z₁*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₁ v₁) z₂)=
      dysonSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
        W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) p := by
  have h := dysonDescentPhaseCycleProduct_eq_signed_cycle x t u₁ v₁ u₂ v₂ W₁ W₂ Z₁ Z₂
    hWU₁ hWU₂ hZU₁ hZU₂ false false false false hp
  rw [dysonSignedSteepPhaseCycle_false_eq] at h
  exact h

end
end AggarwalHuang
